module

public import NonzeroQFT.PlusBoxLimitRestrictionBonds
public import NonzeroQFT.TorusBoundaryComparison
public import IsingI.Wired.Local
public import IsingI.Wall
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! Boundary comparison for increasing observations. The critical wired
arm tends to zero, so the plus spin at every fixed site has vanishing mean. -/

@[expose] public section
noncomputable section
namespace IsingI.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

variable {r : ℕ} {b : Site → ℝ}

private theorem rearrange (a b c d : ℝ) :
    a * b + c * d ≤ min a c * min b d + max a c * max b d := by
  rcases le_total a c with h | h <;> rcases le_total b d with k | k
  · simp [min_eq_left h, min_eq_left k, max_eq_right h, max_eq_right k]
  · rw [min_eq_left h, max_eq_right h, min_eq_right k, max_eq_left k]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, max_eq_left h, min_eq_left k, max_eq_right k]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, max_eq_left h, min_eq_right k, max_eq_left k, add_comm]

private theorem comparison (hb : ∀ x, b x ≤ 1) (σ τ : BoxConfig r) :
    boxExteriorWeight r criticalBeta b σ * weight criticalBeta .plus τ ≤
      boxExteriorWeight r criticalBeta b (σ ⊓ τ) * weight criticalBeta .plus (σ ⊔ τ) := by
  have hs (x : Site) :
      boxExteriorSpin r b (σ ⊓ τ) x = min (boxExteriorSpin r b σ x) (localSpin .plus τ x) ∧
      localSpin .plus (σ ⊔ τ) x = max (boxExteriorSpin r b σ x) (localSpin .plus τ x) := by
    by_cases hx : x ∈ box r
    · cases ha : σ ⟨x,hx⟩ <;> cases hc : τ ⟨x,hx⟩ <;>
        norm_num [boxExteriorSpin, localSpin, hx, ha, hc, Pi.inf_apply, Pi.sup_apply, min_def, max_def]
    · simp [boxExteriorSpin, localSpin, hx, min_eq_left (hb x), max_eq_right (hb x)]
  rw [boxExteriorWeight_eq_bonds, plus_weight_eq_bonds, boxExteriorWeight_eq_bonds,
    plus_weight_eq_bonds, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ criticalBeta_nonneg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [(hs _).1, (hs _).1, (hs _).2, (hs _).2]
  exact rearrange _ _ _ _

/-- Domination compares the entire finite law, including local tests of either sign. -/
theorem expectation_le_plus (hb : ∀ x, b x ≤ 1) {F : BoxConfig r → ℝ} (hf : Monotone F) :
    boxExteriorExpectation r criticalBeta b F ≤ boxExpectation r criticalBeta .plus F := by
  let W := boxExteriorWeight r criticalBeta b
  let P := weight (r := r) criticalBeta .plus
  let G (σ : BoxConfig r) := F σ - F ⊥
  have hw (σ) : 0 < W σ := Real.exp_pos _
  have hp (σ) : 0 < P σ := Real.exp_pos _
  have hg (σ) : 0 ≤ G σ := sub_nonneg.mpr (hf bot_le)
  have hz : 0 < ∑ σ, W σ := Finset.sum_pos (fun _ _ => hw _) Finset.univ_nonempty
  have hy : 0 < ∑ σ, P σ := Finset.sum_pos (fun _ _ => hp _) Finset.univ_nonempty
  have h := four_functions_theorem_univ (fun σ => G σ * W σ) P W (fun σ => G σ * P σ)
    (fun σ => mul_nonneg (hg σ) (hw σ).le) (fun σ => (hp σ).le) (fun σ => (hw σ).le)
    (fun σ => mul_nonneg (hg σ) (hp σ).le) (by
      intro σ τ
      rw [mul_assoc, mul_left_comm (W (σ ⊓ τ))]
      exact mul_le_mul (show G σ ≤ G (σ ⊔ τ) from sub_le_sub (hf le_sup_left) le_rfl)
        (comparison hb σ τ) (mul_pos (hw σ) (hp τ)).le (hg _))
  apply (div_le_div_iff₀ hz hy).mpr
  simp only [G, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  change (∑ σ, F σ * W σ) * (∑ σ, P σ) ≤ (∑ σ, F σ * P σ) * (∑ σ, W σ)
  linear_combination h

private theorem mean_plus_eq (x : ↥(box r)) :
    DSS.mean (Wall.J (box r)) (Wall.boundaryField r) x =
      boxExpectation r criticalBeta .plus (fun σ => localSpin .plus σ x.val) := by
  have he (σ : BoxConfig r) : localSpin .plus σ x.val = DSS.sgn (σ x) := by
    rw [localSpin, dite_eq_left x.property]
    rfl
  simp only [DSS.mean, DSS.average, DSS.part, Wall.mass_boundaryField, boxExpectation, he,
    mul_comm (weight criticalBeta .plus _)]
  congr! 3

/-- Moving the probe a fixed distance from the center still leaves an
arbitrarily deep zero-field neighborhood. -/
theorem plus_tendsto_zero (x : Site) :
    Tendsto (fun n => boxExpectation n criticalBeta .plus (fun σ => localSpin .plus σ x))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (latticeRadius x)] with n hn
    exact ha.trans_le (boxExpectation_plus_spin_nonneg n criticalBeta_nonneg x
      (mem_box_iff_latticeRadius_le.mpr hn))
  intro a ha
  obtain ⟨k, hk, hka⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (wiredArm_tendsto_zero.eventually (gt_mem_nhds ha))).exists
  filter_upwards [eventually_gt_atTop (latticeRadius x + k)] with n hn
  let u : ↥(box n) := ⟨x, mem_box_iff_latticeRadius_le.mpr (by omega)⟩
  refine lt_of_le_of_lt ?_ hka
  rw [← show (DSS.mean (Wall.J (box n)) (Wall.boundaryField n) u) =
    boxExpectation n criticalBeta .plus (fun σ => localSpin .plus σ x) from mean_plus_eq u]
  apply Wall.mean_le_wiredArm _ u k hk _ (Wall.boundaryField_nonneg n)
  intro y hy
  change latticeRadius (y.val - x) < k at hy
  have hx := mem_box_iff_latticeRadius_le.mpr (le_refl (latticeRadius x))
  have hm := mem_box_iff_latticeRadius_le.mpr hy.le
  rw [Wall.boundaryField, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro d _
  have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx d.1)
  have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm d.1)
  rw [Pi.sub_apply] at h2
  apply ite_eq_right
  split <;> omega

end IsingI.Gibbs
end
