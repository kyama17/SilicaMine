# Blueprint — issue #77: crosscheck 是正（tooling）

** scope**: 22 本の `scripts/crosscheck/*.py` + `_common.py` + `audit_runner.py` のみを後方互換に改修する。Lean 証明・定理数・corpus・公開数値・paper text は凍結。`discrepancy_class` は **report-only の追加キー**でありゲートに使わない（contract.json §discrepancy_class を遵守）。

## DAG（leaf-first）

```
Phase A (_common.py)  ──┬──> Phase C (HIGH 2 本) ──┐
                        ├──> Phase D (残り file-input) ├─> Phase F (regression)
Phase B (audit_runner) ─┴──> Phase E (alias 明示) ──┘
```

A と B は独立に着手可。C / D / E は A（B は C 以降の伝播確認に必要）に依存。F は全てに依存。

---

## Phase A — `Checker.verify_pin` + `discrepancy_class` 追加キー

**対象**: `scripts/crosscheck/_common.py`（contract §files_allowed_to_change の先頭）。

1. `Checker.__init__(self, task_id, discrepancy_classes=None)` に `self.discrepancy_classes = list(discrepancy_classes or [])` を追加。**既定 `[]`**（既存 22 本のシグネチャ互換を維持）。
2. `verify_pin(self, path, sha256, census=None, module=None)` を追加:
   - `path.read_bytes()` を `hashlib.sha256(...).hexdigest()` で照合、不一致なら `self.check(False, ...)` ではなく明示的な失敗（既存 `opentitan-fifo.py` の `SystemExit` 流儀に合わせるか、`check` 経由で `failures` に積む — Stage 3 判断。いずれにせよ `pass=false` に繋がること）。
   - `census` が指定された場合 `collections.Counter(c["type"] for c in cells)` を突き合わせ（`opentitan-fifo.py` の `CELL_CENSUS` と同型）。
   - `module` は JSON 内のモジュール選択ラベル（任意、診断用）。
3. `finish()` の `report` に `"discrepancy_class": self.discrepancy_classes` を **`pass` の隣に追加キーとして**挿入。既存キー `task_id/checks/failures/pass` の意味・値は変更しない。

**検証**

```bash
python3 -c 'import sys; sys.path.insert(0,"scripts/crosscheck"); import _common; c=_common.Checker("t"); print(c.discrepancy_classes)'
# expect: []   exit 0
```

---

## Phase B — `audit_runner.run_crosscheck()` の report-only 伝播

**対象**: `scripts/audit_runner.py`。

1. `run_crosscheck()` の返り dict に `"discrepancy_class": (report or {}).get("discrepancy_class", [])` を追加。**`pass` / `checks` / `failures` / `exit_code` の算出式は一切変更しない。**
2. `crosscheck_ok = crosscheck["pass"] is not False` は現状維持。`overall_pass` も `discrepancy_class` を読まない。6 本の非 `Checker` スクリプトは report にキーが無いので既定 `[]` になる（自然な後方互換）。
3. `lint_contract` / vacuity / mutants のロジックは触らない。

**検証（伝播だけ、ゲート不変）**

```bash
python3 scripts/audit_runner.py research/tasks/width-div --no-log | python3 -c \
  'import json,sys; d=json.load(sys.stdin); print(d["crosscheck"].get("discrepancy_class",[]), d["crosscheck"]["pass"])'
# expect: [] True   exit 0（gate が discrepancy_class で変わらないこと）
```

---

## Phase C — HIGH リスク 2 本の移行（順序固定）

### C1 `curiosity-blindspot.py`（最初）

- `Checker("curiosity-blindspot", discrepancy_classes=["Another copy"])` に変更。
- 実在する 3 入力に `verify_pin`: `data/filtered.json` = `c752f6df…`, `data/ranked.json` = `52f3daf3…`, `data/ports.json` = `a35e675a…`（contract §frozen_hashes の実値を使用）。
- `past_mutants.json` は**存在しない**ため pin しない（contract §absent_anchor_note）。Stage 3 は `data/mutants.json`（`fd9a7a8e…`）を pin するか、optional path を no-op のまま残すかを明示出力で表明する。両方とも許容だが「上流統計の再計算である」旨を report に残すこと。
- `discrepancy_class=["Another copy"]` の意味: 記録済み JSON の pin 不一致 = どの定義を copy とみなしたかの共有誤読を露呈する（Diffo の silent agreement に対応）。**gate には使わない。**

```bash
python3 scripts/audit_runner.py research/tasks/curiosity-blindspot --no-log
# expect: exit 0, crosscheck.pass=true
```

### C2 `fifo-depth-harness.py`（C1 の後）

- `Checker` 経由に統一（現在は独自 `report` で `Checker.finish()` 非使用）。`discrepancy_classes=["Too weak"]`。
- 3 入力に `verify_pin` + census: `fifo_d2_w1.json` = `f04ec8f6…`, `fifo_d3_w1.json` = `7a0fc14e…`, `fifo_d4_w1.json` = `7c0cd894…`。census は `Counter(c["type"] for c in module["cells"])` を script 内定数と照合（新規定数は Stage 3 が実値から算出、frozen corpus は変更しない）。
- 生成 Lean `SilicaMine/Spec/Gen/FifoD{2,3,4}.lean` は部分文字列照合を残しつつ **SHA pin を追加**（`6c9f4c20…` / `6f9b2da3…` / `23c9b67c…`）。意味再実装への完全置換は本タスク範囲外（frozen Lean を変えないため、文字列 check の挙動は維持）。
- 5 saboteur の検出自体は既存ロジックを維持（K1 を満たすこと）。

```bash
python3 scripts/audit_runner.py research/tasks/fifo-depth-harness --no-log
# expect: exit 0, crosscheck.pass=true, saboteurs 5/5 caught
```

---

## Phase D — 残り file-input スクリプトのみ pin（pure-formula には強制しない）

**pin が「意味を持つ」のは入力ファイルを読む 9 本のみ。** 以下のように扱う。

| script | 現状 | 対応 |
| --- | --- | --- |
| `model-reduce-bench.py` | SHA のみ / census ✗ | S → **S+C に昇格** |
| `yosys-param.py` | census のみ / SHA ✗ | **SHA 追加**（census は維持） |
| `yosys-translator.py` | ✗/✗ | **SHA+census 追加**（`data/skid_dw1.json`） |
| `opentitan-fifo.py` | S+C | 変更不要、回帰のみ確認 |
| `prim-arbiter-curiosity.py` | S+C | 変更不要、回帰のみ確認 |
| `yosys-fifo-param.py` | S+C | 変更不要、回帰のみ確認 |
| `yosys-netlist-xshadow.py` | S+C（+version） | 変更不要、回帰のみ確認 |
| `curiosity-blindspot.py` / `fifo-depth-harness.py` | Phase C で対応済み | — |

**pin を付与しない（入力ファイル無しの pure-formula / 定数直書き checker、13 本）**: `arbiter-liveness.py`, `cdc-fifo-async.py`, `deadline-policy.py`, `fp8-nan-bridge.py`, `prim-arbiter-ppc-generic-n.py`, `rtl-arbiter.py`, `softmax-l1.py`, `top2-mask.py`, `width-div.py`, `stateful-x-detector.py`, `x-stateful-width.py`, `sync-fifo-rtl.py`, `prim-arbiter-ppc.py`（alias）。

> これらに「成果物 pin」を強制すると存在しないファイルへの参照を作るだけであり、Diffo の silent agreement 検出に寄与しない。**pure-formula checker には pin を課さない**（contract §kill_criteria K1 の趣旨）。

```bash
for t in model-reduce-bench yosys-param yosys-translator opentitan-fifo \
         prim-arbiter-curiosity yosys-fifo-param yosys-netlist-xshadow; do
  python3 scripts/audit_runner.py research/tasks/$t --no-log || exit 1
done
# expect: all exit 0
```

---

## Phase E — `prim-arbiter-ppc.py` の alias 明示

**対象**: `scripts/crosscheck/prim-arbiter-ppc.py`（530 バイトの `runpy.run_path` ラッパー）。

- 独立カウントではないことを**report-only の追加フィールド**で表明: `"alias_of": "prim-arbiter-curiosity"`, `"independent_verifier": false`。必要なら `discrepancy_class` に `"Another copy"` を積むがゲート不変。
- `scripts/crosscheck/README.md` は frozen（contract §files_explicitly_frozen）につき、**README の「22 本」表は変更しない**。alias の明示はスクリプト出力側で完結させ、「21 独立 + 1 alias」と解釈できるようにする。
- 既存の `crosscheck_ok` 算出は alias でも従来どおり動作することを確認。

```bash
python3 scripts/crosscheck/prim-arbiter-ppc.py | tail -1
# expect: JSON with alias_of / independent_verifier=false; exit 0
```

---

## Phase F — regression /  purity gate

1. **全 21 チェック可能 task dir が pass**（alias は C5 経由で確認）:

```bash
for t in arbiter-liveness cdc-fifo-async curiosity-blindspot deadline-policy \
  fifo-depth-harness fp8-nan-bridge model-reduce-bench opentitan-fifo \
  prim-arbiter-curiosity prim-arbiter-ppc-generic-n rtl-arbiter softmax-l1 \
  stateful-x-detector sync-fifo-rtl top2-mask width-div x-stateful-width \
  yosys-fifo-param yosys-netlist-xshadow yosys-param yosys-translator; do
  python3 scripts/audit_runner.py research/tasks/$t --no-log || exit 1
done
# expect: all exit 0; crosscheck.pass != false everywhere
```

2. **定理数 / corpus 不変**:

```bash
python3 scripts/check_counts.py --strict   # expect: PASS (corpus 915/1535/84), exit 0
python3 scripts/claims.py check            # expect: claims: 42 / PASS, exit 0
```

3. **frozen anchor 不変**（contract §frozen_hashes / §supporting_frozen_hashes を全件再ハッシュ）:

```bash
python3 - <<'PY'
import hashlib, json
c = json.load(open("research/tasks/crosscheck-audit-remediation/contract.json"))
bad = [p for grp in ("frozen_hashes","supporting_frozen_hashes")
       for p,h in c[grp].items()
       if hashlib.sha256(open(p,"rb").read()).hexdigest() != h]
print("hash mismatches:", bad)
raise SystemExit(1 if bad else 0)
PY
# expect: hash mismatches: []   exit 0
```

4. **空白 / purity**:

```bash
git diff --check                    # expect: exit 0
git diff --name-only | grep -E '\.lean$|^paper/|^papers/|lemma_index|novelty_ledger' \
  && exit 1 || true                 # expect: no matches (frozen artifact untouched)
```

5. **K1 再確認**: 各 checker の sabotage / refutation  switches が依然として失敗を生むことを 1 本以上で確認（失敗できない crosscheck は decoration）。

**Exit criteria（G3 相当）**: 21 本すべて `audit_runner.py` exit 0、corpus 915/1535/84、`claims: 42`、全 SHA 一致、`git diff --check` 0、frozen artifact の diff ゼロ、alias 明示済み、`discrepancy_class` がゲートに入っていないこと。

---

## 最終境界チェック（Blueprint を閉じる前に）

- [ ] Lean skeleton を作っていない（本タスクは Lean 証明なし）。
- [ ] `docs/novelty_ledger.md` を触っていない（controller 所有）。
- [ ] commit / push / label / issue / PR / publish / arXiv / Zenodo 操作をしていない。
- [ ] 外部 oracle を TCB に入れていない。RTL/original-program transfer を主張していない。
