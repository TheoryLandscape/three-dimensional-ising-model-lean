module

public import QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.Definition
import IsingI.CommonUnits
import IsingI.Every
import IsingI.Universal
import NonzeroQFT.Magnetization

/-! The six statements on the magnetization field. The two translations
below retain the sequence, normalization, limiting law and reconstruction. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField

open Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

private theorem scaling_limit {ν : CriticalState} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {μ : FieldLaw} {W : WightmanFamily 2}
    (h : IsingI.FieldLimit ν a z μ W) : IsScalingLimit ν a z μ W :=
  ⟨h.mesh, h.convergence, h.nonzero, h.centered, h.reconstruction⟩

private theorem non_gaussian_limit {ν : CriticalState} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {μ : FieldLaw} {W : WightmanFamily 2}
    (h : IsingI.NonGaussianLimit ν a z μ W) : IsNonGaussianScalingLimit ν a z μ W :=
  ⟨h.mesh, h.convergence, h.nonzero, h.centered, h.reconstruction,
    h.marginal, h.negative, h.truncated⟩

/-- The spin sum is measurable at every positive spacing. Weak convergence
of the given laws therefore suffices for the weak field limit. -/
private theorem weak_field_limit {ν : CriticalState} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {μ : FieldLaw} (ha : IsVanishingMesh a)
    (hw : Tendsto (fun j => rescaledFieldLaw ν (a j) (z (a j))) atTop (𝓝 μ)) :
    IsWeakFieldLimit ν atTop a z μ :=
  ⟨Eventually.of_forall fun j =>
    ConstructiveQFT.Model.Ising3D.ScalingLimit.isMagnetizationAtMesh (ha.1 j), hw⟩

/-! ## Scaling limit -/

/-- A₁. Existence in positive deterministic units. -/
theorem exists_nonzero_qft_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (W : WightmanFamily 2), IsScalingLimit ν a z μ W := by
  obtain ⟨ν, a, z, μ, W, h⟩ := IsingI.exists_nonzero_qft_limit
  exact ⟨ν, a, z, μ, W, scaling_limit h⟩

/-- A₁′. Every variance test uses this one limit. -/
theorem exists_nonzero_qft_limit_all_tests (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (W : WightmanFamily 2),
      IsScalingLimit ν a z μ W ∧ ∀ p : NormalizationTest,
        let c := (standardDeviation μ p)⁻¹
        0 < standardDeviation μ p ∧ ∃ T : WightmanFamily 2,
          IsQFTLimit ν p a (μ.map (fun ω => c • ω)) T ∧
          ∀ n f, T.W n f = (c : ℂ) ^ n * W.W n f := by
  obtain ⟨a, z, μ, W, h, hp⟩ := IsingI.exists_nonzero_qft_limit_all_tests ν
  refine ⟨a, z, μ, W, scaling_limit h, fun p => ?_⟩
  obtain ⟨hc, T, ht, hw⟩ := hp p
  exact ⟨inv_pos.mp hc, T, ht, hw⟩

/-- A₂. Moment convergence and reconstruction hold on the given sequence. -/
theorem every_subsequential_limit_is_qft (ν : CriticalState) (a : ℕ → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) (ha : IsVanishingMesh a)
    (hw : Tendsto (fun j => rescaledFieldLaw ν (a j) (z (a j))) atTop (𝓝 μ))
    (hn : IsNonzeroLaw μ) : ∃ W : WightmanFamily 2, IsScalingLimit ν a z μ W := by
  obtain ⟨W, h⟩ := IsingI.every_subsequential_limit_is_qft ν a z μ ha
    (weak_field_limit ha hw) hn
  exact ⟨W, scaling_limit h⟩

/-! ## Non-Gaussianity -/

/-- B₁. Non-Gaussianity for one limit and its reconstruction. -/
theorem exists_non_gaussian_qft_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (W : WightmanFamily 2), IsNonGaussianScalingLimit ν a z μ W := by
  obtain ⟨ν, a, z, μ, W, h⟩ := IsingI.exists_non_gaussian_qft_limit
  exact ⟨ν, a, z, μ, W, non_gaussian_limit h⟩

/-- B₁′. Both fourth-order conclusions persist under every change of unit. -/
theorem exists_non_gaussian_qft_limit_all_tests (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (W : WightmanFamily 2),
      IsNonGaussianScalingLimit ν a z μ W ∧ ∀ p : NormalizationTest,
        let c := (standardDeviation μ p)⁻¹
        0 < standardDeviation μ p ∧ ∃ T : WightmanFamily 2,
          IsNonGaussianQFTLimit ν p a (μ.map (fun ω => c • ω)) T ∧
          ∀ n f, T.W n f = (c : ℂ) ^ n * W.W n f := by
  obtain ⟨a, z, μ, W, h, hp⟩ := IsingI.exists_non_gaussian_qft_limit_all_tests ν
  refine ⟨a, z, μ, W, non_gaussian_limit h, fun p => ?_⟩
  obtain ⟨hc, T, ht, hw⟩ := hp p
  exact ⟨inv_pos.mp hc, T, ht, hw⟩

/-- B₂. Non-Gaussianity for every nonzero weak limit. -/
theorem every_subsequential_limit_is_non_gaussian_qft (ν : CriticalState) (a : ℕ → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) (ha : IsVanishingMesh a)
    (hw : Tendsto (fun j => rescaledFieldLaw ν (a j) (z (a j))) atTop (𝓝 μ))
    (hn : IsNonzeroLaw μ) : ∃ W : WightmanFamily 2, IsNonGaussianScalingLimit ν a z μ W := by
  obtain ⟨W, h⟩ := IsingI.every_subsequential_limit_is_non_gaussian_qft ν a z μ ha
    (weak_field_limit ha hw) hn
  exact ⟨W, non_gaussian_limit h⟩

end QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField
