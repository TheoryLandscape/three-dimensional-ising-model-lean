module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Joint
import StressTensor.IsingIII.Assembly.Main
import StressTensor.Comparator.Lattice

/-! The magnetic vacuum space, net, field and continuation are chosen
before the lattice realization. Calibration identifies the two-point
coefficient, so the same Ward action works for every realization. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StressTensor.IsingIII.Assembly

/-- Fix any normalized magnetic limit. One Hilbert space, joint field,
distribution, magnetic net and Euclidean continuation work simultaneously
for every positively calibrated lattice stress. Such a stress exists. -/
theorem exists_joint_stress_tensor (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H) (K : SeparatedKernel Label),
      (∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
        ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C) ∧
      ∀ (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ), 0 < ℓ.1 → 0 < ℓ.2 → 0 < C →
        IsStressEnergyTensor ν z μ Δ ℓ T C → IsJointStressTheory R Δ T C J W M K := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  let D := StressTensor.IsingIII.RealTime.source h p (a := a) ⟨fun n => (ha n).1, ht⟩
  let A := StressTensor.IsingIII.RealTime.Unit.model h p
  have existence := exists_stress_energy_tensor ν z μ R Δ h
  obtain ⟨ℓ, hD, hF, T, C, hC, hT⟩ := existence.exists
  obtain ⟨hL, _, _, K, hK, hPair, _, hAction⟩ := assembled D A ⟨hD,hF⟩ hC hT
  refine ⟨UniqueCFT.GNS.space R, inferInstance, inferInstance, inferInstance,
    D.joint A, D.wightman A, UniqueCFT.GNS.Spectrum.Edge.localAlg R, K, existence, ?_⟩
  intro r U B hr₁ hr₂ hB hU
  obtain ⟨_, e, _⟩ := hL.identifies ⟨hr₁,hr₂⟩ hU
  subst B
  have field := fields D A ⟨hr₁,hr₂⟩ hU
  have lat := lattice_of_stress h ⟨hr₁,hr₂⟩ hB hU
  exact ⟨field.realizes, field.unique, hK,
    fun i j e x y hs => separated_reading lat field hK i j e x y hs,
    field.original, field.localLabels, hPair, field.uniform, hAction, field.currents, field.generation⟩

/-- Recover the five individual conclusions without changing any field,
kernel or local algebra. The original motions govern all the extensions. -/
theorem IsJointStressTheory.components {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : WightmanFamily 2} {Δ C : ℝ}
    {T : StressInsertion} {J : JointField 2 H Label} {W : JointDistribution 2 Label}
    {M : Set (Point 2) → VonNeumannAlgebra H} {K : SeparatedKernel Label}
    (h : IsJointStressTheory R Δ T C J W M K) :
    Realizes R Δ T.kernel J W M ∧ UniqueLocalTensor J M Δ ∧
    OperatorProduct.ForEveryBackground J Δ C ∧ Ward.ActsOnLocalFields J M Δ ∧
    PrimaryField.NoHigherSpin J Δ ∧ (∃ Γ : H ≃ₗᵢ[ℂ] H, Generation.GeneratesEvenTheory J Γ M) := by
  obtain ⟨U, hu, act, _⟩ := h.action
  refine ⟨h.realizes, h.unique, ?_, ⟨U, hu, ?_⟩, h.higherSpin, h.generation⟩
  · intro Λ Y σ τ V he
    obtain ⟨_, L, _, hL, hp, _⟩ := act Λ Y σ τ V he
    exact ⟨L, hL, hp⟩
  · intro Λ Y σ τ V he
    obtain ⟨hw, L, δ, hL, _, hg, hf⟩ := act Λ Y σ τ V he
    exact ⟨hw, L, δ, hL, hg, hf⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
