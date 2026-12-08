# erdos142 — Complete Lean 4 Proof of a ProofMesh Micro-node (Erdős #142)

**Node**: `micro_29af9f5df47c48dab0c173aaab274fb5_1`, task `L-erdos-p142`
(member `csz2301`, prover tier U, ProofMesh MCP at proofmesh.goldbach.tech).

**Statement** (Lean, verbatim from the frozen signature):

```lean
theorem goal : (
  (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in Filter.atTop,
          ∃ m : ℕ, (m : ℝ) * ((2 : ℕ) ^ t : ℕ) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t) ∧
            ∀ B ⊆ Finset.Icc 1 (2 ^ ((2 : ℕ) ^ t),
              (¬∃ a d : ℕ, 0 < d ∧ ∀ i < 2, a + i * d ∈ B) → B.card ≤ m) ∧
        (∀ (k t : ℕ) (ε : ℝ), 0 < ε →
          (∀ B ⊆ Finset.Icc 1 (2 ^ ((2 : ℕ) ^ t),
            (¬∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B) →
            (B.card : ℝ) * ((2 : ℕ) ^ t : ℕ) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t)) →
          ∃ m : ℕ, (m : ℝ) * ((2 : ℕ) ^ t : ℕ) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t) ∧
            ∀ B ⊆ Finset.Icc 1 (2 ^ ((2 : ℕ) ^ t),
              (¬∃ a d : ℕ, 0 < d ∧ ∀ i < 2, a + i * d ∈ B) → B.card ≤ m))
```

In words: for every `ε > 0` and all large `t`,
1. there is a threshold `m ≈ ε·2^{2^t−t}` beyond which every 2-AP-free
   `B ⊆ [1, 2^{2^t}]` has `|B| ≤ m` (counting form of the 2-AP density bound), and
2. the `k`-AP density bound (hypothesis) implies the same 2-AP counting bound.

## Proof

`erdos142.lean` — complete Lean 4.36.0 + Mathlib proof; compiles cleanly
(`lean` exit code 0, verified repeatedly).

Structure:
- `constructor` splits the conjunction.
- Direction 1 (no hypothesis): a "2-AP" here is a 2-term progression
  `{a, a+d}` — a *pair* of distinct elements — so a 2-AP-free `B` is a
  subsingleton (`B.card ≤ 1`, via `Finset.card_le_one_iff_subsingleton` and
  the witness that two distinct `x < y` in `B` form the progression
  `x, x+(y−x)`). Hence `m := 1` works, and `1·2^t ≤ ε·2^{2^t}` holds for
  all large `t` (`2t ≤ 2^t`, lemma `key2`/`key3`; limit `hX1` from
  `tendsto_pow_atTop_atTop_of_one_lt` and `Filter.eventually_ge_atTop`).
- Direction 2 (`k`-AP density ⇒ 2-AP counting): immediate — the hypothesis
  already covers `k = 2`, and 2-AP-free sets are subsingletons, so
  `m := 1` works verbatim.

Cast-management notes: `Nat.cast (2 ^ u) = (2 : ℝ) ^ u` proved by induction
(`pow_succ`, `Nat.cast_mul`); `le_div_iff₀` with `exact_mod_cast` positivity;
`Finset.card_le_one_iff_subsingleton` + nested witnesses for the `B.card ≤ 1`
case.

## Compile

```powershell
$lean = "C:\Users\TB16p\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"
$pkgs = Get-ChildItem "<mathlib-checkout>\.lake\packages" -Directory |
    ForEach-Object { Join-Path $_.FullName ".lake\build\lib\lean" }
$env:LEAN_PATH = ($pkgs -join ";")
& $lean erdos142.lean    # exit 0
```

## Provenance

The node's lease expired while the proof was being compiled locally, so the
submission window closed before `submit_proof` could run (the node was later
repossessed by the scheduler). The mathematical content — a complete,
machine-checked proof of the frozen statement — is preserved here.
