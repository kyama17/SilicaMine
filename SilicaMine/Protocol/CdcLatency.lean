import SilicaMine.Protocol.CdcFifo

/-!
# End-to-end latency of the two-clock FIFO under a bounded reader gap

`CdcFifo.lean` proves only *safety* (occupancy, underflow, data order) for the
two-clock FIFO under an arbitrary writer/reader interleaving.  It says nothing
about *when* an accepted value is emitted: the reader clock may be ticked
arbitrarily rarely, so a delay bound needs a service hypothesis.

This module adds the minimal such hypothesis — a **bounded reader gap**
(`ReaderGap sched P`: every `P` consecutive global steps contain a reader
tick) — and proves the discrete rate-latency (gap) server bound specialised to
the frozen FIFO:

* `cdc_delay_bound` : if item `k` is accepted at step `t`, it is emitted within
  `depth * P - 1` further global steps, for **all** depths `≥ 1`, **all**
  gaps `P ≥ 2`, **all** schedules with the gap, and **all** inputs.
* `service_within_window`, `first_pop_within`,
  `pops_advance_while_pending` : the service skeleton (`j` pops in `j * P`
  steps while `j` items are pending; the first pop lands one step earlier
  because the accepting step is a writer tick).
* `cdc_delay_attained_d1_p2`, `cdc_delay_attained_d2_p3` : sharpness — delay
  exactly `1` at `(depth, P) = (1, 2)` and exactly `5` at `(2, 3)`.
* `cdc_delay_P2` : at `P = 2` the delay is at most `1` **independently of the
  depth**, so the headline constant `depth * P - 1` is an upper bound, and
  sharp only for `P ≥ 3`.
* `cdc_delay_unbounded` : without `ReaderGap` no depth-only bound exists, so
  the gap hypothesis cannot be dropped.
* `cdc_depth_sizing` : `W ≤ depth + R` for accepted writes (no drops counter).

Honesty note on the synchroniser.  `cdcStep`'s reader branch reads
`s.pushed[s.pops.length]?` directly, i.e. the reader sees the writer's list
**immediately**: the model has sampling lag zero.  A theorem of the form
"delay ≥ two-flop synchroniser latency" is therefore *false* in this model, not
merely unproved (`no_sync_stage`: a single reader tick drains the item), and is deferred to a separate `sampleLag` layer with its own G0.

Scope and non-claims: no mathematical novelty (this is the discrete
rate-latency server bound of network calculus); no probabilistic/metastability
model; no offered-load throughput or drops counter (the model silently
discards blocked writes and `inp` is indexed by the accepted count); no
pointer wrap-around (that is the safety layer above).  The claims concern
*accepted* writes only.

Amendments to the frozen companion signatures (recorded in
`research/tasks/cdc-latency/contract.json`, `amendments`): `first_pop_within`
and `pops_advance_while_pending` need `1 ≤ depth` (at `depth = 0` nothing is
ever accepted, so the conclusions are false), and
`pops_advance_while_pending` additionally needs the acceptance hypothesis
`occupancy < depth` at `t` (an unbounded run of reader ticks after `t` leaves
the item unaccepted, so fewer than `j` pops occur).  The headline
`cdc_delay_bound` already carries both hypotheses and is unchanged.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol

variable {α : Type}

/-! ## Frozen definitions -/

/-- Every `P` consecutive global steps contain at least one reader tick.

This is the discrete rate-latency (gap) hypothesis: it replaces any assumption
on the average ratio of the two clocks, and it is a deterministic worst case
(no rate, no distribution, no jitter). -/
def ReaderGap (sched : Nat → Clock) (P : Nat) : Prop :=
  ∀ s, ∃ t', s ≤ t' ∧ t' < s + P ∧ sched t' = Clock.reader

/-- Number of accepted-but-unread values. -/
def occupancy {α : Type} (s : CdcState α) : Nat :=
  s.pushed.length - s.pops.length

/-- `DelayLe depth sched inp t k Δ`: the write accepted at step `t` (item `k`)
has been emitted by the state after `t + Δ + 1` steps, i.e. its end-to-end
delay is at most `Δ` global steps. -/
def DelayLe {α : Type} (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k Δ : Nat) : Prop :=
  k + 1 ≤ (cdcRun depth sched inp (t + Δ + 1)).pops.length

/-- `DelayLe` is decidable, with the underlying `Nat` comparison as the
instance: this makes `Nat.find` well-typed and lets `decide` compute on
concrete schedules (a `Classical.propDecidable` fallback would not reduce). -/
instance delayLeDecidable (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k : Nat) : DecidablePred (DelayLe depth sched inp t k) := fun Δ =>
  inferInstanceAs (Decidable (k + 1 ≤ (cdcRun depth sched inp (t + Δ + 1)).pops.length))

/-- The least delay (used only in the derived `delay_eq_natFind` corollary; the
headline stays in the relational form so it carries no proof argument). -/
noncomputable def delay {α : Type} (depth : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (t k : Nat) (h : ∃ Δ, DelayLe depth sched inp t k Δ) : Nat :=
  Nat.find h

/-- `k` writer ticks then one reader tick, period `k + 1`. -/
def blockSched (k : Nat) : Nat → Clock :=
  fun t => if t % (k + 1) = k then Clock.reader else Clock.writer

/-! ## Step-level monotonicity

`cdcStep` only ever appends to `pops` / `pushed`, so a step never shortens
either list; and only a reader tick can grow `pops`. -/

theorem pops_len_succ_le (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp (t + 1)).pops.length ≤
      (cdcRun depth sched inp t).pops.length + 1 := by
  show (cdcStep depth sched inp t (cdcRun depth sched inp t)).pops.length ≤
    (cdcRun depth sched inp t).pops.length + 1
  unfold cdcStep
  split
  · split <;> simp
  · split <;> simp

theorem pops_len_step (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp t).pops.length ≤
      (cdcRun depth sched inp (t + 1)).pops.length := by
  show (cdcRun depth sched inp t).pops.length ≤
    (cdcStep depth sched inp t (cdcRun depth sched inp t)).pops.length
  unfold cdcStep
  split
  · split <;> simp
  · split <;> simp

theorem pushed_len_step (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp t).pushed.length ≤
      (cdcRun depth sched inp (t + 1)).pushed.length := by
  show (cdcRun depth sched inp t).pushed.length ≤
    (cdcStep depth sched inp t (cdcRun depth sched inp t)).pushed.length
  unfold cdcStep
  split
  · split <;> simp
  · split <;> simp

theorem pops_len_succ_of_not_reader (depth : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (t : Nat) (h : sched t ≠ Clock.reader) :
    (cdcRun depth sched inp (t + 1)).pops.length =
      (cdcRun depth sched inp t).pops.length := by
  show (cdcStep depth sched inp t (cdcRun depth sched inp t)).pops.length = _
  cases hs : sched t with
  | writer =>
      simp only [cdcStep, hs]
      split <;> rfl
  | reader => exact absurd hs h

theorem pops_len_mono (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    {s t : Nat} (h : s ≤ t) :
    (cdcRun depth sched inp s).pops.length ≤
      (cdcRun depth sched inp t).pops.length := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans ih (pops_len_step depth sched inp n)

theorem pushed_len_mono (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    {s t : Nat} (h : s ≤ t) :
    (cdcRun depth sched inp s).pushed.length ≤
      (cdcRun depth sched inp t).pushed.length := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans ih (pushed_len_step depth sched inp n)

/-- Without reader ticks, no pop occurs: the emitted list is constant. -/
theorem pops_len_eq_of_no_reader (depth : Nat) (sched : Nat → Clock)
    (inp : Nat → α) {s t : Nat} (hst : s ≤ t)
    (h : ∀ j, s ≤ j → j < t → sched j ≠ Clock.reader) :
    (cdcRun depth sched inp t).pops.length =
      (cdcRun depth sched inp s).pops.length := by
  have key : ∀ n, s ≤ n →
      (∀ j, s ≤ j → j < n → sched j ≠ Clock.reader) →
      (cdcRun depth sched inp n).pops.length =
        (cdcRun depth sched inp s).pops.length := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; rfl
    | succ n hn ih =>
        intro h
        rw [pops_len_succ_of_not_reader depth sched inp n
          (h n hn (Nat.lt_succ_self n))]
        exact ih fun j hj hjn => h j hj (by omega)
  exact key t hst h

/-! ## The first reader tick after a given step -/

/-- The first reader tick at or after `t`, with minimality: no earlier step in
`[t, t')` is a reader tick. -/
theorem exists_first_reader {sched : Nat → Clock} {P : Nat} (hP : 1 ≤ P)
    (hgap : ReaderGap sched P) (t : Nat) :
    ∃ t', t ≤ t' ∧ t' < t + P ∧ sched t' = Clock.reader ∧
      ∀ j, t ≤ j → j < t' → sched j ≠ Clock.reader := by
  refine ⟨Nat.find (hgap t), (Nat.find_spec (hgap t)).1,
    (Nat.find_spec (hgap t)).2.1, (Nat.find_spec (hgap t)).2.2, ?_⟩
  intro j hj hjt hjr
  have htlt : Nat.find (hgap t) < t + P := (Nat.find_spec (hgap t)).2.1
  have hpj : t ≤ j ∧ j < t + P ∧ sched j = Clock.reader :=
    ⟨hj, by omega, hjr⟩
  have hle := Nat.find_min' (hgap t) hpj
  omega

/-- A reader tick completes one pop by the end of the enclosing gap window,
provided the queue is nonempty at the start. -/
theorem service_within_window (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hP : 1 ≤ P) (hgap : ReaderGap sched P) (t : Nat)
    (hne : (cdcRun depth sched inp t).pops.length <
      (cdcRun depth sched inp t).pushed.length) :
    (cdcRun depth sched inp t).pops.length + 1 ≤
      (cdcRun depth sched inp (t + P)).pops.length := by
  obtain ⟨t', htle, htlt, htr, hno⟩ := exists_first_reader hP hgap t
  have hconst : (cdcRun depth sched inp t').pops.length =
      (cdcRun depth sched inp t).pops.length :=
    pops_len_eq_of_no_reader depth sched inp htle hno
  have hmono : (cdcRun depth sched inp t).pushed.length ≤
      (cdcRun depth sched inp t').pushed.length := pushed_len_mono depth sched inp htle
  have hlt : (cdcRun depth sched inp t').pops.length <
      (cdcRun depth sched inp t').pushed.length := by
    rw [hconst]
    exact lt_of_lt_of_le hne hmono
  have hstep : (cdcRun depth sched inp (t' + 1)).pops.length =
      (cdcRun depth sched inp t').pops.length + 1 := by
    show (cdcStep depth sched inp t' (cdcRun depth sched inp t')).pops.length = _
    cases hs : sched t' with
    | writer => rw [hs] at htr; exact absurd htr (by simp)
    | reader =>
        simp only [cdcStep, hs]
        rw [List.getElem?_eq_getElem hlt]
        simp
  calc (cdcRun depth sched inp t).pops.length + 1
      = (cdcRun depth sched inp (t' + 1)).pops.length := by rw [hstep, hconst]
    _ ≤ (cdcRun depth sched inp (t + P)).pops.length := pops_len_mono depth sched inp (by omega)

/-- The sharp first window: a writer tick at `t` already guarantees a pop by
state `t + P`, one step earlier than `service_within_window` would give (the
`-1` of `depth * P - 1` comes from here).  The queue is nonempty either way:
if the write is accepted it is fresh, and if it is blocked the queue is full.

`hd : 1 ≤ depth` is necessary: at `depth = 0` nothing is ever accepted and the
conclusion is false (see `contract.json`, `amendments`). -/
theorem first_pop_within (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k) :
    (cdcRun depth sched inp t).pops.length + 1 ≤
      (cdcRun depth sched inp (t + P)).pops.length := by
  obtain ⟨t', htle, htlt, htr, hno⟩ := exists_first_reader (by omega : 1 ≤ P) hgap t
  have hconst : (cdcRun depth sched inp t').pops.length =
      (cdcRun depth sched inp t).pops.length :=
    pops_len_eq_of_no_reader depth sched inp htle hno
  have ht1 : t + 1 ≤ t' := by
    have hne : t' ≠ t := by
      intro heq
      rw [heq] at htr
      rw [hsched] at htr
      exact Clock.noConfusion htr
    omega
  have hlt : (cdcRun depth sched inp t').pops.length <
      (cdcRun depth sched inp t').pushed.length := by
    rw [hconst]
    by_cases hroom : occupancy (cdcRun depth sched inp t) < depth
    · unfold occupancy at hroom
      have hpush : (cdcRun depth sched inp (t + 1)).pushed.length =
          (cdcRun depth sched inp t).pushed.length + 1 := by
        show (cdcStep depth sched inp t (cdcRun depth sched inp t)).pushed.length = _
        cases hs : sched t with
        | writer =>
            simp only [cdcStep, hs]
            split
            · simp
            · rename_i hnot
              exact absurd hroom hnot
        | reader => rw [hs] at hsched; exact absurd hsched (by simp)
      have hpops_le : (cdcRun depth sched inp t).pops.length ≤ k := by
        rw [← hpushed]
        exact no_underflow depth sched inp t
      have hmono : (cdcRun depth sched inp (t + 1)).pushed.length ≤
          (cdcRun depth sched inp t').pushed.length := pushed_len_mono depth sched inp ht1
      omega
    · have hne : (cdcRun depth sched inp t).pops.length <
          (cdcRun depth sched inp t).pushed.length := by
        unfold occupancy at hroom
        have := no_underflow depth sched inp t
        omega
      have hmono : (cdcRun depth sched inp t).pushed.length ≤
          (cdcRun depth sched inp t').pushed.length := pushed_len_mono depth sched inp htle
      omega
  have hstep : (cdcRun depth sched inp (t' + 1)).pops.length =
      (cdcRun depth sched inp t').pops.length + 1 := by
    show (cdcStep depth sched inp t' (cdcRun depth sched inp t')).pops.length = _
    cases hs : sched t' with
    | writer => rw [hs] at htr; exact absurd htr (by simp)
    | reader =>
        simp only [cdcStep, hs]
        rw [List.getElem?_eq_getElem hlt]
        simp
  calc (cdcRun depth sched inp t).pops.length + 1
      = (cdcRun depth sched inp (t' + 1)).pops.length := by rw [hstep, hconst]
    _ ≤ (cdcRun depth sched inp (t + P)).pops.length := pops_len_mono depth sched inp (by omega)

/-! ## The `P = 2` corner: the occupancy is at most one

With a reader tick in every two steps there can be no two consecutive writer
ticks, so the queue never holds more than one value and an accepting writer
tick always finds an empty queue.  This is what makes the delay at `P = 2`
exactly one, independently of the depth. -/

/-- A writer tick is immediately followed by a reader tick when the gap is 2. -/
theorem next_reader_of_writer {sched : Nat → Clock} (hgap : ReaderGap sched 2)
    {t : Nat} (hs : sched t = Clock.writer) : sched (t + 1) = Clock.reader := by
  obtain ⟨t', ht1, ht2, htr⟩ := hgap t
  have hc : t' = t ∨ t' = t + 1 := by omega
  rcases hc with rfl | rfl
  · rw [hs] at htr
    exact absurd htr (by simp)
  · exact htr

/-- A reader tick never increases the occupancy. -/
theorem occ_reader_le (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) (h : sched t = Clock.reader) :
    occupancy (cdcRun depth sched inp (t + 1)) ≤
      occupancy (cdcRun depth sched inp t) := by
  unfold occupancy
  show (cdcStep depth sched inp t (cdcRun depth sched inp t)).pushed.length -
      (cdcStep depth sched inp t (cdcRun depth sched inp t)).pops.length ≤
    (cdcRun depth sched inp t).pushed.length -
      (cdcRun depth sched inp t).pops.length
  simp only [cdcStep, h]
  split
  · rename_i d hd
    have hlt : (cdcRun depth sched inp t).pops.length <
        (cdcRun depth sched inp t).pushed.length := by
      by_contra hge
      push Not at hge
      rw [List.getElem?_eq_none (by simpa using hge)] at hd
      simp at hd
    simp only [List.length_append, List.length_singleton]
    omega
  · exact le_rfl

/-- A reader tick that starts from an occupancy of at most one empties the
queue. -/
theorem occ_reader_zero (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) (h : sched t = Clock.reader)
    (h1 : occupancy (cdcRun depth sched inp t) ≤ 1) :
    occupancy (cdcRun depth sched inp (t + 1)) = 0 := by
  unfold occupancy at h1 ⊢
  show (cdcStep depth sched inp t (cdcRun depth sched inp t)).pushed.length -
      (cdcStep depth sched inp t (cdcRun depth sched inp t)).pops.length = 0
  by_cases hlt : (cdcRun depth sched inp t).pops.length <
      (cdcRun depth sched inp t).pushed.length
  · rw [show (cdcRun depth sched inp t).pushed[(cdcRun depth sched inp t).pops.length]? =
        some ((cdcRun depth sched inp t).pushed[(cdcRun depth sched inp t).pops.length])
        from List.getElem?_eq_getElem hlt]
    simp only [cdcStep, h, List.length_append, List.length_singleton]
    have := no_underflow depth sched inp t
    omega
  · rw [show (cdcRun depth sched inp t).pushed[(cdcRun depth sched inp t).pops.length]? = none
        from List.getElem?_eq_none.mpr (by omega)]
    simp only [cdcStep, h]
    exact Nat.sub_eq_zero_of_le (by omega)

/-- A writer tick that starts from an empty queue leaves at most one value. -/
theorem occ_writer_le (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) (h : sched t = Clock.writer)
    (h0 : occupancy (cdcRun depth sched inp t) = 0) :
    occupancy (cdcRun depth sched inp (t + 1)) ≤ 1 := by
  unfold occupancy at h0 ⊢
  show (cdcStep depth sched inp t (cdcRun depth sched inp t)).pushed.length -
      (cdcStep depth sched inp t (cdcRun depth sched inp t)).pops.length ≤ 1
  simp only [cdcStep, h]
  split
  · simp only [List.length_append, List.length_singleton]
    omega
  · omega

/-- Under `ReaderGap sched 2` the occupancy never exceeds one, and an accepting
writer tick always sees an empty queue. -/
theorem occ_le_one_of_gap_two (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (hgap : ReaderGap sched 2) (t : Nat) :
    occupancy (cdcRun depth sched inp t) ≤ 1 ∧
      (sched t = Clock.writer → occupancy (cdcRun depth sched inp t) = 0) := by
  induction t with
  | zero =>
      constructor
      · simp [occupancy, cdcRun]
      · intro _
        simp [occupancy, cdcRun]
  | succ t ih =>
      constructor
      · by_cases hs : sched t = Clock.writer
        · exact occ_writer_le depth sched inp t hs (ih.2 hs)
        · have hr : sched t = Clock.reader := by
            cases hs' : sched t <;> simp_all
          exact le_trans (occ_reader_le depth sched inp t hr) ih.1
      · intro hs'
        have hr : sched t = Clock.reader := by
          have hne : sched t ≠ Clock.writer := by
            intro hw
            obtain ⟨t', ht1, ht2, htr⟩ := hgap t
            have hc : t' = t ∨ t' = t + 1 := by omega
            rcases hc with rfl | rfl
            · rw [hw] at htr
              exact absurd htr (by simp)
            · rw [hs'] at htr
              exact absurd htr (by simp)
          cases hs2 : sched t <;> simp_all
        exact occ_reader_zero depth sched inp t hr ih.1

/-- `min (a + 1) b ≤ min a b + 1`. -/
theorem min_succ_le (a b : Nat) : min (a + 1) b ≤ min a b + 1 := by
  rcases le_total a b with h | h
  · rw [Nat.min_eq_left h]
    by_cases h2 : a + 1 ≤ b
    · rw [Nat.min_eq_left h2]
    · rw [Nat.min_eq_right (by omega)]
      omega
  · rw [Nat.min_eq_right h, Nat.min_eq_right (by omega)]
    omega

/-- While at least `m` items are pending (after the acceptance at `t`), `m`
reader windows pop at least `m` items.  The `k + 1` cap is what the acceptance
at `t` adds to the `k` writes already present. -/
theorem pops_ge_min_accepted (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k)
    (hroom : occupancy (cdcRun depth sched inp t) < depth)
    (m : Nat) (hm : 1 ≤ m) :
    min ((cdcRun depth sched inp t).pops.length + m) (k + 1) ≤
      (cdcRun depth sched inp (t + m * P)).pops.length := by
  have hpush : (cdcRun depth sched inp (t + 1)).pushed.length = k + 1 := by
    unfold occupancy at hroom
    show (cdcStep depth sched inp t (cdcRun depth sched inp t)).pushed.length = k + 1
    cases hs : sched t with
    | writer =>
        simp only [cdcStep, hs]
        split
        · simp [hpushed]
        · rename_i hnot
          exact absurd hroom hnot
    | reader => rw [hs] at hsched; exact absurd hsched (by simp)
  induction m, hm using Nat.le_induction with
  | base =>
      have h1 : min ((cdcRun depth sched inp t).pops.length + 1) (k + 1) =
          (cdcRun depth sched inp t).pops.length + 1 := by
        have hpops_le : (cdcRun depth sched inp t).pops.length ≤ k := by
          rw [← hpushed]
          exact no_underflow depth sched inp t
        rw [Nat.min_eq_left (by omega)]
      rw [h1, Nat.one_mul]
      exact first_pop_within depth P sched inp hd hP hgap t k hsched hpushed
  | succ n hn ih =>
      have hmid : t + (n + 1) * P = (t + n * P) + P := by ring
      rw [hmid]
      have hcap : k + 1 ≤ (cdcRun depth sched inp (t + n * P)).pushed.length := by
        have hnP : 1 ≤ n * P := Nat.mul_pos (by omega : 0 < n) (by omega : 0 < P)
        have h1 : t + 1 ≤ t + n * P := by omega
        exact le_trans (le_of_eq hpush.symm) (pushed_len_mono depth sched inp h1)
      by_cases hbig : k + 1 ≤ (cdcRun depth sched inp (t + n * P)).pops.length
      · calc min ((cdcRun depth sched inp t).pops.length + (n + 1)) (k + 1)
            ≤ k + 1 := Nat.min_le_right _ _
          _ ≤ (cdcRun depth sched inp (t + n * P)).pops.length := hbig
          _ ≤ (cdcRun depth sched inp ((t + n * P) + P)).pops.length :=
              pops_len_mono depth sched inp (by omega)
      · have hne : (cdcRun depth sched inp (t + n * P)).pops.length <
            (cdcRun depth sched inp (t + n * P)).pushed.length := by omega
        have hpop := service_within_window depth P sched inp (by omega) hgap
          (t + n * P) hne
        calc min ((cdcRun depth sched inp t).pops.length + (n + 1)) (k + 1)
            ≤ min ((cdcRun depth sched inp t).pops.length + n) (k + 1) + 1 :=
              min_succ_le _ _
          _ ≤ (cdcRun depth sched inp (t + n * P)).pops.length + 1 :=
              Nat.add_le_add_right ih 1
          _ ≤ (cdcRun depth sched inp ((t + n * P) + P)).pops.length := hpop

/-- `j` pops within `j * P` steps, index-bounded by the target item `k`.

The naive "`m` items drain in `m * P` steps" form is false (reader ticks on an
empty queue absorb windows), and so is the version without the acceptance
hypothesis: an unbounded run of reader ticks after `t` may leave item `k`
unaccepted.  Hence `hroom`; `hd` is needed for the same reason as in
`first_pop_within`. -/
theorem pops_advance_while_pending (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k)
    (hroom : occupancy (cdcRun depth sched inp t) < depth)
    (j : Nat)
    (hj : j ≤ k + 1 - (cdcRun depth sched inp t).pops.length) :
    (cdcRun depth sched inp t).pops.length + j ≤
      (cdcRun depth sched inp (t + j * P)).pops.length := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have hpops : (cdcRun depth sched inp t).pops.length ≤ k := by
      rw [← hpushed]
      exact no_underflow depth sched inp t
    have hle : (cdcRun depth sched inp t).pops.length + j ≤ k + 1 := by omega
    calc (cdcRun depth sched inp t).pops.length + j
        = min ((cdcRun depth sched inp t).pops.length + j) (k + 1) := by
          rw [Nat.min_eq_left hle]
      _ ≤ (cdcRun depth sched inp (t + j * P)).pops.length :=
          pops_ge_min_accepted depth P sched inp hd hP hgap t k hsched hpushed
            hroom j hjpos

/-! ## Headline: the bounded-gap delay bound -/

/-- **Headline.**  If item `k` is accepted at global step `t` and every `P`
consecutive steps contain a reader tick, then the item is emitted within
`depth * P - 1` further global steps.  The constant is exact for `P ≥ 3`
(`cdc_delay_attained_d2_p3`) and an upper bound at `P = 2`, where the sharp
value is `1` (`cdc_delay_P2`). -/
theorem cdc_delay_bound (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k)
    (hroom : occupancy (cdcRun depth sched inp t) < depth) :
    DelayLe depth sched inp t k (depth * P - 1) := by
  unfold DelayLe
  have hprod : 1 ≤ depth * P :=
    Nat.mul_pos (by omega : 0 < depth) (by omega : 0 < P)
  have hpops_le : (cdcRun depth sched inp t).pops.length ≤ k := by
    rw [← hpushed]
    exact no_underflow depth sched inp t
  set n := k + 1 - (cdcRun depth sched inp t).pops.length with hn
  have hnpos : 1 ≤ n := by omega
  have hnle : n ≤ depth := by
    unfold occupancy at hroom
    omega
  have hmain := pops_ge_min_accepted depth P sched inp hd hP hgap t k hsched
    hpushed hroom n hnpos
  have hmin : min ((cdcRun depth sched inp t).pops.length + n) (k + 1) = k + 1 := by
    have h : (cdcRun depth sched inp t).pops.length + n = k + 1 := by omega
    rw [h, Nat.min_self]
  have hgoal : k + 1 ≤ (cdcRun depth sched inp (t + n * P)).pops.length := by
    rw [← hmin]
    exact hmain
  have hle : t + n * P ≤ t + depth * P := by
    have : n * P ≤ depth * P := Nat.mul_le_mul_right P hnle
    omega
  have hfin := le_trans hgoal (pops_len_mono depth sched inp hle)
  have harith : t + (depth * P - 1) + 1 = t + depth * P := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hprod]
  simpa [harith] using hfin

/-! ## `P = 2`: the headline constant is not sharp -/

/-- At `P = 2` two consecutive writer ticks would violate the gap, so the
occupancy never exceeds one and the delay is at most `1`, independently of the
depth.  Hence `depth * P - 1` is an upper bound but **not** sharp at `P = 2`;
sharpness is claimed only for `P ≥ 3`. -/
theorem cdc_delay_P2 (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (hd : 1 ≤ depth) (hgap : ReaderGap sched 2) (t k : Nat)
    (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k)
    (hroom : occupancy (cdcRun depth sched inp t) < depth) :
    DelayLe depth sched inp t k 1 := by
  unfold DelayLe
  -- an accepting writer tick under gap 2 finds an empty queue
  have hz : occupancy (cdcRun depth sched inp t) = 0 :=
    (occ_le_one_of_gap_two depth sched inp hgap t).2 hsched
  have hpops : (cdcRun depth sched inp t).pops.length = k := by
    unfold occupancy at hz
    have h1 := no_underflow depth sched inp t
    omega
  have hreader : sched (t + 1) = Clock.reader := next_reader_of_writer hgap hsched
  -- the accepted write lands in the empty queue
  have hpush : (cdcRun depth sched inp (t + 1)).pushed.length = k + 1 := by
    unfold occupancy at hz
    show (cdcStep depth sched inp t (cdcRun depth sched inp t)).pushed.length = k + 1
    cases hs : sched t with
    | writer =>
        simp only [cdcStep, hs]
        split
        · simp [hpushed]
        · rename_i hnot
          omega
    | reader => rw [hs] at hsched; exact absurd hsched (by simp)
  have hpops1 : (cdcRun depth sched inp (t + 1)).pops.length = k := by
    rw [pops_len_succ_of_not_reader depth sched inp t (by rw [hsched]; simp), hpops]
  have hlt : (cdcRun depth sched inp (t + 1)).pops.length <
      (cdcRun depth sched inp (t + 1)).pushed.length := by omega
  have hstep : (cdcRun depth sched inp (t + 1 + 1)).pops.length =
      (cdcRun depth sched inp (t + 1)).pops.length + 1 := by
    show (cdcStep depth sched inp (t + 1) (cdcRun depth sched inp (t + 1))).pops.length = _
    simp only [cdcStep, hreader]
    rw [List.getElem?_eq_getElem hlt]
    simp
  show k + 1 ≤ (cdcRun depth sched inp (t + 1 + 1)).pops.length
  rw [hstep, hpops1]

/-! ## Impossibility without the gap hypothesis -/

/-- Without `ReaderGap` there is no bound depending only on the depth: for
every `B` the prefix schedule `writer` on `0..B`, then `reader`, keeps item `0`
unemitted for `B` steps — and that schedule still satisfies
`ReaderGap (B + 2)`.  Hence the gap parameter cannot be eliminated. -/
theorem cdc_delay_unbounded (depth : Nat) (hd : 1 ≤ depth) (B : Nat) :
    ∃ (sched : Nat → Clock) (inp : Nat → Unit),
      ReaderGap sched (B + 2) ∧ sched 0 = Clock.writer ∧
      (cdcRun depth sched inp 0).pushed.length = 0 ∧
      ¬ DelayLe depth sched inp 0 0 B := by
  refine ⟨fun t => if t ≤ B then Clock.writer else Clock.reader,
    fun _ => (), ?_, by simp, rfl, ?_⟩
  · intro s
    refine ⟨max s (B + 1), Nat.le_max_left _ _, ?_, ?_⟩
    · have h1 : s ≤ s + B + 1 := by omega
      have h2 : B + 1 ≤ s + B + 1 := by omega
      have h3 : max s (B + 1) ≤ s + B + 1 := Nat.max_le_of_le_of_le h1 h2
      omega
    · have h1 : B + 1 ≤ max s (B + 1) := Nat.le_max_right _ _
      have hle : ¬ max s (B + 1) ≤ B := by omega
      simp [hle]
  · unfold DelayLe
    have hpops : (cdcRun depth (fun t => if t ≤ B then Clock.writer else Clock.reader)
        (fun _ => ()) (B + 1)).pops.length = 0 := by
      have hconst := pops_len_eq_of_no_reader depth
        (fun t => if t ≤ B then Clock.writer else Clock.reader) (fun _ => ())
        (s := 0) (t := B + 1) (by omega) ?_
      · simpa [cdcRun] using hconst
      · intro j _ hj
        have hjb : j ≤ B := by omega
        show (if j ≤ B then Clock.writer else Clock.reader) ≠ Clock.reader
        rw [if_pos hjb]
        exact fun h => Clock.noConfusion h
    rw [show 0 + B + 1 = B + 1 by omega, hpops]
    omega

/-! ## Depth sizing for accepted writes -/

/-- Each pop consumes a distinct reader tick. -/
theorem pops_length_le_rTime (depth : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (t : Nat) :
    (cdcRun depth sched inp t).pops.length ≤ rTime sched t := by
  induction t with
  | zero => simp [cdcRun, rTime]
  | succ n ih =>
      have hstep : (cdcRun depth sched inp (n + 1)).pops.length ≤
          (cdcRun depth sched inp n).pops.length + 1 :=
        pops_len_succ_le depth sched inp n
      cases hs : sched n with
      | writer =>
          have hwr : rTime sched (n + 1) = rTime sched n := by
            simp [rTime, hs]
          have hnr : sched n ≠ Clock.reader := by rw [hs]; simp
          rw [hwr, pops_len_succ_of_not_reader depth sched inp n hnr]
          exact ih
      | reader =>
          have hwr : rTime sched (n + 1) = rTime sched n + 1 := by
            simp [rTime, hs]
          rw [hwr]
          omega

/-- Accepted-write depth sizing: `W ≤ depth + R`, with no drops counter and no
offered-load claim (blocked writes are silently discarded by `cdcStep`). -/
theorem cdc_depth_sizing (depth : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (W t : Nat)
    (hW : W ≤ (cdcRun depth sched inp t).pushed.length) :
    W ≤ depth + rTime sched t := by
  have h1 := no_overflow depth sched inp t
  have h2 := no_underflow depth sched inp t
  have h3 := pops_length_le_rTime depth sched inp t
  omega

/-- `DelayLe` is exactly the `Nat.find` interface for `delay`. -/
theorem delay_eq_natFind (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k Δ : Nat) (h : DelayLe depth sched inp t k Δ) :
    delay depth sched inp t k ⟨Δ, h⟩ ≤ Δ :=
  Nat.find_min' ⟨Δ, h⟩ h

/-! ## Sharpness witnesses -/

/-- The periodic schedule `(W^k R)^ω` satisfies the gap hypothesis with window
`k + 1`. -/
theorem blockSched_gap (k : Nat) : ReaderGap (blockSched k) (k + 1) := by
  intro s
  refine ⟨s + (k - s % (k + 1)), by omega, ?_, ?_⟩
  · omega
  · show (if (s + (k - s % (k + 1))) % (k + 1) = k then Clock.reader
      else Clock.writer) = Clock.reader
    have hmod : (s + (k - s % (k + 1))) % (k + 1) = k := by
      have hdiv := Nat.div_add_mod s (k + 1)
      have hr : s % (k + 1) ≤ k := by
        have := Nat.mod_lt s (by omega : 0 < k + 1)
        omega
      have ht : s + (k - s % (k + 1)) = (k + 1) * (s / (k + 1)) + k := by omega
      rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, if_pos rfl]

/-- Sharpness at `depth = 1`, `P = 2`: on the alternating schedule `W R W R …`
item `0` is accepted at step `0` and emitted at step `1`, so the delay is
exactly `1` (and not `0`). -/
theorem cdc_delay_attained_d1_p2 :
    ∃ (sched : Nat → Clock) (inp : Nat → Unit),
      ReaderGap sched 2 ∧ sched 0 = Clock.writer ∧
      (cdcRun 1 sched inp 0).pushed.length = 0 ∧
      occupancy (cdcRun 1 sched inp 0) < 1 ∧
      DelayLe 1 sched inp 0 0 1 ∧ ¬ DelayLe 1 sched inp 0 0 0 := by
  refine ⟨blockSched 1, fun _ => (), blockSched_gap 1, by decide, rfl, by decide,
    by decide, by decide⟩

/-- Sharpness at `depth = 2`, `P = 3`: on `W W R W W R …` item `2` is accepted
at step `3` and emitted at step `8`, so the delay is exactly `5 = depth * P -
1` (and not `4`).  This kills the off-by-one constant: the `- 1` is necessary.
-/
theorem cdc_delay_attained_d2_p3 :
    ∃ (sched : Nat → Clock) (inp : Nat → Unit),
      ReaderGap sched 3 ∧ sched 3 = Clock.writer ∧
      (cdcRun 2 sched inp 3).pushed.length = 2 ∧
      occupancy (cdcRun 2 sched inp 3) < 2 ∧
      DelayLe 2 sched inp 3 2 5 ∧ ¬ DelayLe 2 sched inp 3 2 4 := by
  refine ⟨blockSched 2, fun _ => (), blockSched_gap 2, by decide, by decide,
    by decide, by decide, by decide⟩

/-! ## The model has zero sampling lag (honesty check) -/

/-- **No synchroniser stage.**  The reader branch reads
`pushed[pops.length]?` directly, so a *single* reader tick after the acceptance
already drains the item: on `W R W R …` at depth `1` the queue is empty after
step `1`, i.e. the writer's list is visible to the reader with sampling lag
zero.  A theorem "the first reader tick cannot see a fresh write (two-flop
synchroniser costs at least one extra reader tick)" is therefore **false** in
this model, not merely unproved; it needs a separate `sampleLag` layer and a
separate contract (`blueprint.md` §6). -/
theorem no_sync_stage :
    (cdcRun 1 (blockSched 1) (fun _ => ()) 2).pops.length = 1 ∧
      (cdcRun 1 (blockSched 1) (fun _ => ()) 2).pushed.length = 1 := by
  constructor <;> decide

end SilicaMine.Protocol
