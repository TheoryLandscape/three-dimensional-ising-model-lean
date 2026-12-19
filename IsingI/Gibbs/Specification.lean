module

public import QFTModel.Ising3D.StatisticalMechanics.Definition.Gibbs
public import NonzeroQFT.FreeState
public import NonzeroQFT.PlusBoxLimitRestrictionBonds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The conditional law in any finite region of the free state. Exchanging
the spins in that region with an auxiliary pattern leaves all other bonds
unchanged. The resulting finite identity passes to the local limit. -/

@[expose] public section
noncomputable section
namespace IsingI.Gibbs

open Filter MeasureTheory QFTModel.Ising3D.StatisticalMechanics
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology

variable {Λ S : Finset Site} {F : SpinConfiguration → ℝ} {β : ℝ} {r : ℕ}

theorem mem_incident {e : BoxBond} :
    e ∈ incidentBonds Λ ↔ e.1 ∈ Λ ∨ boxBondTarget e ∈ Λ := by
  rw [incidentBonds, Finset.mem_union, Finset.mem_product, Finset.mem_image]
  simp only [Finset.mem_univ, and_true, Finset.mem_product]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨x,i⟩, hx, rfl⟩
    simpa [boxBondTarget]
  · intro h
    exact ⟨(boxBondTarget e, e.2), h, by simp [boxBondTarget]⟩

theorem local_continuous (hf : DependsOn F (S : Set Site)) : Continuous F := by
  let restrict (σ : SpinConfiguration) (i : ↥S) := σ i.val
  let extend (η : ↥S → Bool) := fillRegion S (fun _ => false) η
  have hr : Continuous restrict := continuous_pi fun i => continuous_apply i.val
  have he : Continuous (F ∘ extend) := continuous_of_discreteTopology
  have h : F = (F ∘ extend) ∘ restrict := by
    funext σ
    exact hf fun p hp => by simp [extend, restrict, fillRegion, show p ∈ S from hp]
  rw [h]
  exact he.comp hr

private def supportRegion (Λ : Finset Site) : Finset Site :=
  Λ ∪ ((incidentBonds Λ).image Prod.fst ∪ (incidentBonds Λ).image boxBondTarget)

private theorem inside (e : BoxBond) (he : e ∈ incidentBonds Λ) :
    e.1 ∈ supportRegion Λ ∧ boxBondTarget e ∈ supportRegion Λ :=
  ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
   Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩

theorem average_continuous (β : ℝ) (Λ : Finset Site) (hf : DependsOn F (S : Set Site)) :
    Continuous (gibbsAverage β Λ F) := by
  apply local_continuous (S := S ∪ supportRegion Λ)
  intro σ τ h
  have ha (η : ↥Λ → Bool) (x : Site) (hx : x ∈ S ∪ supportRegion Λ) :
      fillRegion Λ σ η x = fillRegion Λ τ η x := by simp [fillRegion, h x hx]
  have hF (η : ↥Λ → Bool) : F (fillRegion Λ σ η) = F (fillRegion Λ τ η) :=
    hf fun x hx => ha η x (Finset.mem_union_left _ hx)
  have hw (η : ↥Λ → Bool) : gibbsWeight β Λ (fillRegion Λ σ η) =
      gibbsWeight β Λ (fillRegion Λ τ η) := by
    apply congrArg (fun t : ℝ => Real.exp (β * t))
    apply Finset.sum_congr rfl
    intro e he
    have ht := ha η _ (Finset.mem_union_right _ (inside e he).2)
    unfold boxBondTarget at ht
    simp only [QFTModel.Ising3D.spinValue, ha η _ (Finset.mem_union_right _ (inside e he).1), ht]
  simp only [gibbsAverage, hF, hw]

private theorem centered_sum (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration → ℝ)
    (σ : SpinConfiguration) :
    ∑ η : ↥Λ → Bool, (F (fillRegion Λ σ η) - gibbsAverage β Λ F (fillRegion Λ σ η)) *
      gibbsWeight β Λ (fillRegion Λ σ η) = 0 := by
  have he (η τ : ↥Λ → Bool) : fillRegion Λ (fillRegion Λ σ η) τ = fillRegion Λ σ τ := by
    funext p
    by_cases hp : p ∈ Λ <;> simp [fillRegion, hp]
  have hz : 0 < ∑ η : ↥Λ → Bool, gibbsWeight β Λ (fillRegion Λ σ η) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [gibbsAverage, he, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    div_mul_cancel₀ _ hz.ne', sub_self]

private def replace (Λ : Finset Site) (σ : BoxConfig r) (η : ↥Λ → Bool) : BoxConfig r :=
  fun i => if h : i.val ∈ Λ then η ⟨i.val,h⟩ else σ i

private theorem replace_eq (h : Λ ⊆ box r) (σ : BoxConfig r) (η : ↥Λ → Bool) :
    extendBoxConfig (replace Λ σ η) = fillRegion Λ (extendBoxConfig σ) η := by
  funext p
  by_cases hp : p ∈ Λ
  · simp [fillRegion, extendBoxConfig, replace, hp, h hp]
  · simp [fillRegion, extendBoxConfig, replace, hp]

private theorem factor (h : supportRegion Λ ⊆ box r) (σ : BoxConfig r) :
    ∃ c : ℝ, ∀ η : ↥Λ → Bool,
      weight β .free (replace Λ σ η) = gibbsWeight β Λ (fillRegion Λ (extendBoxConfig σ) η) * c := by
  have hΛ : Λ ⊆ box r := Finset.subset_union_left.trans h
  have hb : incidentBonds Λ ⊆ plusBoxBonds r :=
    fun e he => mem_plusBoxBonds.mpr (.inl (h (inside e he).1))
  let b (τ : BoxConfig r) (e : BoxBond) := localSpin .free τ e.1 * localSpin .free τ (boxBondTarget e)
  refine ⟨Real.exp (β * ∑ e ∈ plusBoxBonds r \ incidentBonds Λ, b σ e), fun η => ?_⟩
  have outside (x : Site) (hx : x ∉ Λ) :
      localSpin .free (replace Λ σ η) x = localSpin .free σ x := by simp [localSpin, replace, hx]
  have agree (x : Site) (hx : x ∈ box r) :
      localSpin .free (replace Λ σ η) x = QFTModel.Ising3D.spinValue (fillRegion Λ (extendBoxConfig σ) η) x := by
    rw [← replace_eq hΛ]
    simp [localSpin, QFTModel.Ising3D.spinValue, extendBoxConfig, hx]
  rw [← boxExteriorWeight_zero, boxExteriorWeight_eq_bonds]
  simp only [boxExteriorSpin_zero]
  rw [gibbsWeight, ← Real.exp_add, ← mul_add]
  apply congrArg (fun t : ℝ => Real.exp (β * t))
  rw [← Finset.sum_sdiff hb, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    rw [agree _ (h (inside e he).1), agree _ (h (inside e he).2)]
    rfl
  · apply Finset.sum_congr rfl
    intro e he
    have hx := not_or.mp (mt mem_incident.mpr (Finset.mem_sdiff.mp he).2)
    rw [outside _ hx.1, outside _ hx.2]

private theorem free_centered (F : SpinConfiguration → ℝ) (h : supportRegion Λ ⊆ box r) :
    ∫ σ, F σ - gibbsAverage β Λ F σ ∂(freeBoxLaw β r).toMeasure = 0 := by
  let W (τ : BoxConfig r) := (F (extendBoxConfig τ) - gibbsAverage β Λ F (extendBoxConfig τ)) *
    weight β .free τ
  have hΛ : Λ ⊆ box r := Finset.subset_union_left.trans h
  have hw (τ : BoxConfig r) : ∑ η : ↥Λ → Bool, W (replace Λ τ η) = 0 := by
    obtain ⟨c,hc⟩ := factor (β := β) h τ
    simp only [W, hc, replace_eq hΛ, ← mul_assoc, ← Finset.sum_mul, centered_sum, zero_mul]
  let swap (p : BoxConfig r × (↥Λ → Bool)) :=
    (replace Λ p.1 p.2, fun i : ↥Λ => p.1 ⟨i.val, hΛ i.property⟩)
  have hs : Function.Involutive swap := by
    rintro ⟨τ,η⟩
    apply Prod.ext
    · funext i
      by_cases hi : i.val ∈ Λ <;> simp [swap, replace, hi]
    · funext i
      simp [swap, replace]
  have eq := Equiv.sum_comp (hs.toPerm swap) (fun p => W p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  change (∑ τ : BoxConfig r, ∑ η : ↥Λ → Bool, W (replace Λ τ η)) =
    ∑ τ : BoxConfig r, ∑ _ : ↥Λ → Bool, W τ at eq
  simp only [hw, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at eq
  have hz : (Fintype.card (↥Λ → Bool) : ℝ) ≠ 0 := by positivity
  have hsum := (mul_eq_zero.mp eq.symm).resolve_left hz
  change (∫ σ, F σ - gibbsAverage β Λ F σ ∂Measure.sum (fun τ : BoxConfig r =>
    ENNReal.ofReal (freeBoxMass β τ) • Measure.dirac (extendBoxConfig τ))) = 0
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (freeBoxMass_nonneg β r _), smul_eq_mul]
  simp only [freeBoxMass, div_mul_eq_mul_div, ← Finset.sum_div, mul_comm (weight β .free _)]
  exact (congrArg (fun t : ℝ => t / ∑ σ : BoxConfig r, weight β .free σ) hsum).trans (zero_div _)

/-- Free-box limits satisfy the DLR equations, also for nonrectangular regions. -/
theorem free_isGibbs {ν : ProbabilityMeasure SpinConfiguration}
    (hν : IsFreeBoundaryState β ν) : IsGibbsState β ν := by
  intro Λ S F hf
  have cf := local_continuous hf
  have cg := average_continuous β Λ hf
  rw [← sub_eq_zero, ← integral_sub (cf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (cg.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have ht := ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.tendsto_freeBoxLaw hν
  have hl : Tendsto (fun r => ∫ σ, F σ - gibbsAverage β Λ F σ ∂(freeBoxLaw β r).toMeasure)
      atTop (𝓝 (∫ σ, F σ - gibbsAverage β Λ F σ ∂ν.toMeasure)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
      (BoundedContinuousFunction.mkOfCompact ⟨_, cf.sub cg⟩)
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_subset_box (supportRegion Λ)] with r hr
  exact (free_centered F hr).symm

end IsingI.Gibbs
end
