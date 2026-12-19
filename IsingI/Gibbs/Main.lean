module

public import QFTModel.Ising3D.StatisticalMechanics.Definition.Gibbs
import IsingI.Critical
import IsingI.Gibbs.Uniqueness
import UniqueCFT.Lattice.PlaneTranslation
import Mathlib.MeasureTheory.Constructions.Projective

/-! The critical state on the full spin space. -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics

open MeasureTheory

/-- Free cubes converge on all finite spin patterns and determine a single law. -/
theorem exists_unique_critical_free_state :
    ∃! ν : ProbabilityMeasure SpinConfiguration, IsFreeBoundaryState criticalBeta ν :=
  IsingI.exists_unique_critical_free_state

private theorem stationary (ν : CriticalState) : IsTranslationInvariant ν.val := by
  intro a
  let shift (σ : SpinConfiguration) (x : Site) := σ (a + x)
  have hs : Measurable shift := Measurable.of_eval fun _ => measurable_pi_apply _
  let P (I : Finset Site) := ν.val.toMeasure.map (fun σ i => σ (i : ↥I).val)
  have h : IsProjectiveLimit (α := fun _ : Site => Bool) ν.val.toMeasure P := fun _ => rfl
  refine ⟨hs, IsProjectiveLimit.unique ?_ h⟩
  intro I
  have hm : Measurable (I.restrict (π := fun _ => Bool)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  change (ν.val.toMeasure.map shift).map (I.restrict (π := fun _ => Bool)) =
    ν.val.toMeasure.map (I.restrict (π := fun _ => Bool))
  rw [Measure.map_map hm hs]
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (hm.comp hs) (measurableSet_singleton _),
    Measure.map_apply hm (measurableSet_singleton _)]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ν.val.toMeasure.real {σ | (fun i : ↥I => σ (a + i.val)) = y} =
    ν.val.toMeasure.real {σ | (fun i : ↥I => σ i.val) = y}
  simpa only [add_comm a] using UniqueCFT.critical_cylinder_translate ν (fun i : ↥I => i.val) a y

/-- The critical free state is translation invariant and is the unique Gibbs
state among all laws on the infinite lattice. -/
theorem exists_unique_critical_gibbs_state :
    ∃ ν : CriticalState, IsTranslationInvariant ν.val ∧
      ∀ μ : ProbabilityMeasure SpinConfiguration, IsGibbsState criticalBeta μ ↔ μ = ν.val := by
  obtain ⟨ν, hν, _⟩ := exists_unique_critical_free_state
  have hg : IsGibbsState criticalBeta ν := IsingI.Gibbs.free_isGibbs hν
  exact ⟨⟨ν,hν⟩, stationary ⟨ν,hν⟩, fun μ =>
    ⟨fun hμ => IsingI.Gibbs.unique hμ hg, fun e => e.symm ▸ hg⟩⟩

end QFTModel.Ising3D.StatisticalMechanics
