import OMAReductions.R_oeis_a203526_R1

-- Step oeis-a203526.R1.H1: hypothesis H1 of reduction oeis-a203526.R1
-- Credit: @Borns1nn3r
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → d n ∣ v n

open scoped BigOperators
open OMA.S_oeis_a203526 (d f v)

private def primeTable (i : ℕ) : ℕ :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
    151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
    233] : List ℕ).getD i 0

set_option maxRecDepth 4096 in
private theorem primeTable_spec : ∀ i : Fin 51,
    (primeTable i).Prime ∧ Nat.count Nat.Prime (primeTable i) = (i : ℕ) := by
  decide +kernel

private theorem f_eq_primeTable {i : ℕ} (hi : i ≤ 50) : f i = primeTable i := by
  obtain ⟨hp, hcount⟩ := primeTable_spec ⟨i, by omega⟩
  change (primeTable i).Prime at hp
  change Nat.count Nat.Prime (primeTable i) = i at hcount
  change Nat.nth Nat.Prime i = primeTable i
  simpa only [hcount] using Nat.nth_count hp

private def computedProduct (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (primeTable k + primeTable j)

set_option maxRecDepth 4096 in
private theorem checkedDivisibility : ∀ n : Fin 51, d n ∣ computedProduct n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n _ hn
  have heq : v n = computedProduct n := by
    unfold v computedProduct
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hk' := (Finset.mem_Icc.mp hk).2
    have hj' := (Finset.mem_Ico.mp hj).2
    rw [f_eq_primeTable (hk'.trans hn), f_eq_primeTable (by omega : j ≤ 50)]
  rw [heq]
  exact checkedDivisibility ⟨n, by omega⟩
