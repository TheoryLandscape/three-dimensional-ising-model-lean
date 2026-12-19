module

public import IsingI.Gibbs.Specification
public import IsingI.Gibbs.Comparison
import Mathlib.MeasureTheory.Constructions.Projective

/-! Every bounded cylinder observation has the same expectation in every
critical Gibbs state. The comparison is uniform in the outside spins and
requires no invariance hypothesis on the state being tested. -/

@[expose] public section
noncomputable section
namespace IsingI.Gibbs

open Filter MeasureTheory ConstructiveQFT.Model.Ising3D.ScalingLimit
open QFTModel.Ising3D.StatisticalMechanics
open scoped Topology

variable {S : Finset Site} {F : SpinConfiguration → ℝ} {n : ℕ}

private def probe (S : Finset Site) (η : BoxConfig n) : ℝ :=
  ∑ x ∈ S, localSpin .plus η x

private theorem probe_diff (hs : S ⊆ box n) (hf : DependsOn F (S : Set Site))
    (hb : ∀ σ, |F σ| ≤ 1) {η τ : BoxConfig n} (h : η ≤ τ) :
    |F (extendBoxConfig η) - F (extendBoxConfig τ)| ≤ probe S τ - probe S η := by
  have mono (x : Site) (hx : x ∈ S) : localSpin .plus η x ≤ localSpin .plus τ x := by
    have hl := h ⟨x, hs hx⟩
    cases ha : η ⟨x, hs hx⟩ <;> cases hc : τ ⟨x, hs hx⟩ <;>
      norm_num [localSpin, hs hx, ha, hc] at hl ⊢
    exact (by decide : ¬ true ≤ false) hl
  by_cases he : ∀ x ∈ S, extendBoxConfig η x = extendBoxConfig τ x
  · rw [hf he, sub_self, abs_zero]
    exact sub_nonneg.mpr (Finset.sum_le_sum mono)
  push Not at he
  obtain ⟨x,hx,hx'⟩ := he
  have jump : localSpin .plus τ x - localSpin .plus η x = 2 := by
    have hl := h ⟨x, hs hx⟩
    cases ha : η ⟨x, hs hx⟩ <;> cases hc : τ ⟨x, hs hx⟩ <;>
      norm_num [localSpin, hs hx, ha, hc] at hl ⊢
    all_goals first | exact (by decide : ¬ true ≤ false) hl | exact (hx' (by simp_all [extendBoxConfig])).elim
  unfold probe
  rw [← Finset.sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ← jump]
  exact Finset.single_le_sum (f := fun i => localSpin .plus τ i - localSpin .plus η i)
    (fun i hi => sub_nonneg.mpr (mono i hi)) hx

private def cost (S : Finset Site) (n : ℕ) : ℝ :=
  ∑ x ∈ S, boxExpectation n criticalBeta .plus (fun σ => localSpin .plus σ x)

private theorem cost_tendsto (S : Finset Site) : Tendsto (cost S) atTop (𝓝 0) := by
  unfold cost
  simpa using tendsto_finsetSum S (fun x _ => plus_tendsto_zero x)

private theorem probe_sum (b : Site → ℝ) (S : Finset Site) (n : ℕ) :
    boxExteriorExpectation n criticalBeta b (probe S) =
      ∑ x ∈ S, boxExteriorExpectation n criticalBeta b (fun σ => localSpin .plus σ x) := by
  simp only [boxExteriorExpectation, probe, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Every change of exterior data costs at most twice the sum of the plus
magnetizations on the observed sites. -/
private theorem bounded_comparison (hs : S ⊆ box n) (hf : DependsOn F (S : Set Site))
    (hb : ∀ σ, |F σ| ≤ 1) (b : Site → ℝ) (h : ∀ x, |b x| ≤ 1) :
    |boxExteriorExpectation n criticalBeta b (fun η => F (extendBoxConfig η)) -
      boxExpectation n criticalBeta .plus (fun η => F (extendBoxConfig η))| ≤ 2 * cost S n := by
  have hplus : boxExpectation n criticalBeta .plus (probe S) = cost S n :=
    probe_sum (fun _ => 1) S n
  have hlow : -cost S n ≤ boxExteriorExpectation n criticalBeta b (probe S) := by
    rw [probe_sum, cost, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x hx =>
      (abs_le.mp (abs_boxExteriorExpectation_spin_le_plus n criticalBeta_nonneg b
        (fun y _ => h y) x (hs hx))).1
  have hi := expectation_le_plus (r := n) (fun x => (le_abs_self _).trans (h x))
    (F := fun η => probe S η + F (extendBoxConfig η)) (by
      intro η τ hη
      linarith only [(abs_le.mp (probe_diff hs hf hb hη)).2])
  have lo := expectation_le_plus (r := n) (fun x => (le_abs_self _).trans (h x))
    (F := fun η => probe S η - F (extendBoxConfig η)) (by
      intro η τ hη
      linarith only [(abs_le.mp (probe_diff hs hf hb hη)).1])
  simp only [boxExteriorExpectation, boxExpectation, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, add_div, sub_div] at hi lo
  unfold boxExpectation at hplus
  unfold boxExteriorExpectation at hlow
  rw [boxExteriorExpectation, boxExpectation, abs_le]
  constructor <;> linarith only [hi,lo,hplus,hlow]

private theorem box_average (hs : S ⊆ box n) (hf : DependsOn F (S : Set Site))
    (σ : SpinConfiguration) :
    gibbsAverage criticalBeta (box n) F σ =
      boxExteriorExpectation n criticalBeta (spinValue σ) (fun η => F (extendBoxConfig η)) := by
  have he : incidentBonds (box n) = plusBoxBonds n := by
    ext e
    rw [mem_incident, mem_plusBoxBonds]
  have htest (η : BoxConfig n) :
      F (fillRegion (box n) σ η) = F (extendBoxConfig η) :=
    hf fun x hx => by simp [fillRegion, extendBoxConfig, hs hx]
  have hw (η : BoxConfig n) :
      gibbsWeight criticalBeta (box n) (fillRegion (box n) σ η) =
        boxExteriorWeight n criticalBeta (spinValue σ) η := by
    have hv (x : Site) : QFTModel.Ising3D.spinValue (fillRegion (box n) σ η) x =
        boxExteriorSpin n (spinValue σ) η x := by
      by_cases hx : x ∈ box n <;>
        simp [QFTModel.Ising3D.spinValue, fillRegion, boxExteriorSpin, hx, spinValue]
    rw [gibbsWeight, he, boxExteriorWeight_eq_bonds]
    simp only [hv, boxBondTarget]
  simp only [gibbsAverage, htest, hw, boxExteriorExpectation]

/-- Plus-box expectations of each bounded local observable converge to its
expectation under any given critical Gibbs law. -/
theorem tendsto_plus {ν : ProbabilityMeasure SpinConfiguration} (hν : IsGibbsState criticalBeta ν)
    (hf : DependsOn F (S : Set Site)) (hb : ∀ σ, |F σ| ≤ 1) :
    Tendsto (fun n => boxExpectation n criticalBeta .plus (fun η => F (extendBoxConfig η)))
      atTop (𝓝 (∫ σ, F σ ∂ν.toMeasure)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun n => 2 * cost S n) atTop (𝓝 0) := by
    simpa using (cost_tendsto S).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_subset_box S] with n hs
  let a := boxExpectation n criticalBeta .plus (fun η => F (extendBoxConfig η))
  have hi := (average_continuous criticalBeta (box n) hf).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h : ∀ σ, ‖gibbsAverage criticalBeta (box n) F σ - a‖ ≤ 2 * cost S n := by
    intro σ
    rw [Real.norm_eq_abs, box_average hs hf]
    exact bounded_comparison hs hf hb (spinValue σ) (fun x => by cases h : σ x <;> simp [spinValue, h])
  have h' := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (ae_of_all _ h)
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    mul_one, ← hν _ _ _ hf, norm_sub_rev] at h'
  exact h'

/-- The DLR law is unique even without imposing translation invariance. -/
theorem unique {μ ν : ProbabilityMeasure SpinConfiguration} (hμ : IsGibbsState criticalBeta μ)
    (hν : IsGibbsState criticalBeta ν) : μ = ν := by
  classical
  apply Subtype.ext
  change μ.toMeasure = ν.toMeasure
  let P (I : Finset Site) := ν.toMeasure.map (fun σ i => σ (i : ↥I).val)
  have lim : IsProjectiveLimit (α := fun _ : Site => Bool) ν.toMeasure P := fun _ => rfl
  apply IsProjectiveLimit.unique _ lim
  intro S
  have hm : Measurable (S.restrict (π := fun _ => Bool)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  apply Measure.ext_of_singleton
  intro y
  let A := S.restrict (π := fun _ => Bool) ⁻¹' {y}
  have ha : MeasurableSet A := hm (measurableSet_singleton _)
  let F := A.indicator (fun _ => (1 : ℝ))
  have hf : DependsOn F (S : Set Site) := by
    intro σ τ h
    have he : S.restrict σ = S.restrict τ := funext fun i => h i.val i.property
    simp only [F, A, Set.indicator, Set.mem_preimage, he]
  have hb (σ) : |F σ| ≤ 1 := by
    by_cases hx : σ ∈ A <;> simp [F, hx]
  have eq := tendsto_nhds_unique (tendsto_plus hμ hf hb) (tendsto_plus hν hf hb)
  unfold F at eq
  rw [integral_indicator ha, integral_indicator ha, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at eq
  change μ.toMeasure.map (S.restrict (π := fun _ => Bool)) {y} =
    ν.toMeasure.map (S.restrict (π := fun _ => Bool)) {y}
  rw [Measure.map_apply hm (measurableSet_singleton _), Measure.map_apply hm (measurableSet_singleton _)]
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp eq

end IsingI.Gibbs
end
