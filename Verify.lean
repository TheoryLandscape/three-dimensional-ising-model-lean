import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.Sorry
import IsingI.Comparator.MagnetizationField
import IsingI.Comparator.StatisticalMechanics
import UniqueCFT.Comparator.Unique
import StressTensor.IsingIII.Main

/-! Native verification of the public Ising statements.

Each example repeats a type from the pinned statement package and applies
the corresponding proof. No challenge module is imported. The final check
inspects the proof terms and their axiom dependencies. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 240000000

-- QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField

open Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

example :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (W : WightmanFamily 2), IsScalingLimit ν a z μ W :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.exists_nonzero_qft_limit

example (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (W : WightmanFamily 2),
      IsScalingLimit ν a z μ W ∧ ∀ p : NormalizationTest,
        let c := (standardDeviation μ p)⁻¹
        0 < standardDeviation μ p ∧ ∃ T : WightmanFamily 2,
          IsQFTLimit ν p a (μ.map (fun ω => c • ω)) T ∧
          ∀ n f, T.W n f = (c : ℂ) ^ n * W.W n f :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.exists_nonzero_qft_limit_all_tests ν

example (ν : CriticalState) (a : ℕ → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) (ha : IsVanishingMesh a)
    (hw : Tendsto (fun j => rescaledFieldLaw ν (a j) (z (a j))) atTop (𝓝 μ))
    (hn : IsNonzeroLaw μ) : ∃ W : WightmanFamily 2, IsScalingLimit ν a z μ W :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.every_subsequential_limit_is_qft ν a z μ ha hw hn

example :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (W : WightmanFamily 2), IsNonGaussianScalingLimit ν a z μ W :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.exists_non_gaussian_qft_limit

example (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (W : WightmanFamily 2),
      IsNonGaussianScalingLimit ν a z μ W ∧ ∀ p : NormalizationTest,
        let c := (standardDeviation μ p)⁻¹
        0 < standardDeviation μ p ∧ ∃ T : WightmanFamily 2,
          IsNonGaussianQFTLimit ν p a (μ.map (fun ω => c • ω)) T ∧
          ∀ n f, T.W n f = (c : ℂ) ^ n * W.W n f :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.exists_non_gaussian_qft_limit_all_tests ν

example (ν : CriticalState) (a : ℕ → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) (ha : IsVanishingMesh a)
    (hw : Tendsto (fun j => rescaledFieldLaw ν (a j) (z (a j))) atTop (𝓝 μ))
    (hn : IsNonzeroLaw μ) : ∃ W : WightmanFamily 2, IsNonGaussianScalingLimit ν a z μ W :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.every_subsequential_limit_is_non_gaussian_qft ν a z μ ha hw hn

end QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField

-- QFTModel/Ising3D/StatisticalMechanics/Challenge.lean
namespace QFTModel.Ising3D.StatisticalMechanics

open Filter
open scoped Topology

example (ν : CriticalState) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      c * boxSusceptibility ν r ^ 2 / (r : ℝ) ^ 3 ≤ bubbleDiagram ν r ∧
      bubbleDiagram ν r ≤ C * boxSusceptibility ν r ^ 2 / (r : ℝ) ^ 3 :=
  @_root_.QFTModel.Ising3D.StatisticalMechanics.square_bubble ν

example (ν : CriticalState) :
    ∃ c > (0 : ℝ), ∀ x : Fin 4 → Site,
      let P := minimumPairingProduct ν x
      let J := -spinFourthCumulant ν x / 2
      c * P ≤ J ∧ J ≤ P :=
  @_root_.QFTModel.Ising3D.StatisticalMechanics.four_point_comparison ν

example (ν : CriticalState) (f : Fin 4 → NormalizationTest) :
    ∃ c > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) a
      0 < Z ∧ c * Z ≤ -magnetizationFourthCumulant ν a f :=
  @_root_.QFTModel.Ising3D.StatisticalMechanics.fourth_cumulant_gap ν f

end QFTModel.Ising3D.StatisticalMechanics

-- QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped BigOperators Topology

example (ν : CriticalState) :
    ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ),
      IsFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNonGaussianQuantumField μ R ∧
      IsNormalizedConformalField μ Δ ∧ ClassifiesNonzeroLimits ν z μ R Δ :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.exists_unique_cft_limit ν

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/ConformalCharge/Observable/Flow/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (r : ℝ) (hr : 0 < r) :
    ConformalWard μ Δ T r :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow.weak_conformal_ward ν z μ R Δ h ℓ hD hF T C hC hT r hr

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Covariance/Template/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template

open QFTInfra.Foundation MeasureTheory Filter ProbabilityTheory
open scoped Topology

example (ν : CriticalState) (B : SpinConfiguration → Site → Tensor)
    (r : ℕ) (C : ℝ) (H : Point 2 → Tensor) (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ variance (templateSum B H a) ν.val.toMeasure ∧
      variance (templateSum B H a) ν.val.toMeasure ≤ M / a ^ 3 ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |templateSum B H a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template.fixed_template_fluctuation ν B r C H hB hm hC hH hs

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/MovingSite/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MovingSite

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open Filter
open scoped Topology

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (x : Config 2 k) (y : Config 2 m) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (p : ℝ → Fin k → Site) (q : ℝ → Fin m → Site)
    (hp : ∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i)))
    (hq : ∀ j, Tendsto (fun a => latticePoint a (q a j)) (𝓝[>] 0) (𝓝 (y j))) :
    Tendsto (fun a => latticeMoment ν z ℓ a (p a) (q a) A) (𝓝[>] 0)
      (𝓝 (T.kernel k m x y A)) :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MovingSite.tendsto_moving_moment ν z μ R Δ h ℓ hD hF T C hC hT k m x y hs A p q hp hq

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MovingSite

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Deformation/Variation/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped ContDiff

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0) (M : ℝ) :
    ∃ (n : ℕ) (f : Fin n → RealTest) (G : (Fin n → ℝ) → ℝ),
      IsCompactFamily f ∧ ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ (∀ x, |G x| ≤ 1) ∧
      Integrable (fun ψ : TemperedField =>
        fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (wardTest Δ v (f i)))) μ.toMeasure ∧
      M < |∫ ψ : TemperedField,
        fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (wardTest Δ v (f i))) ∂μ.toMeasure| :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation.unbounded_cylindrical_response ν z μ R Δ h v hv hn M

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Deformation/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation

open QFTInfra.Foundation Filter MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology ContDiff

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (φ : Point 2 ≃ₜ Point 2) (hφ : ContDiff ℝ ∞ φ) (hi : ContDiff ℝ ∞ φ.symm)
    (a : Point 2 → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ x, 0 < a x) (p : Point 2)
    (hd : ∃ e f : Point 2, radius e = 1 ∧ radius f = 1 ∧
      radius (fderiv ℝ φ p e) ≠ radius (fderiv ℝ φ p f))
    (U : Set (Point 2)) (hU : U ∈ 𝓝 p) :
    ∃ pull : Test U → RealTest,
      (∀ t y, pull t y = a (φ.symm y) * |(fderiv ℝ φ.symm y).det| * t.val (φ.symm y)) ∧
      (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ t.val)).MutuallySingular
        (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ (pull t))) :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.mutually_singular_deformation ν z μ R Δ h φ hφ hi a ha ha_pos p hd U hU

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Entropy/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy

open QFTInfra.Foundation MeasureTheory Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ¬ ∃ Y : TemperedField → ℝ, Integrable Y μ.toMeasure ∧
      Integrable (fun φ => |Y φ| * Real.log (1 + |Y φ|)) μ.toMeasure ∧
      (∫ φ, Y φ ∂μ.toMeasure) = 0 ∧
      ∀ f g : RealTest, IsCompactFamily ![f, g] →
        (∫ φ, Y φ * (φ f * φ g) ∂μ.toMeasure) = response μ Δ v f g :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy.no_integrable_score ν z μ R Δ h v hv hn

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0)
    (Y : ℝ → SpinConfiguration → ℝ)
    (hY : ∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable (Y a) ν.val.toMeasure ∧
      Integrable (fun σ => |Y a σ| * Real.log (1 + |Y a σ|)) ν.val.toMeasure ∧
      (∫ σ, Y a σ ∂ν.val.toMeasure) = 0)
    (hw : ∀ f g : RealTest, IsCompactFamily ![f, g] →
      Tendsto (fun a => ∫ σ, Y a σ * (((z a : ℝ) * rawMagnetization a σ f) *
        ((z a : ℝ) * rawMagnetization a σ g)) ∂ν.val.toMeasure)
        (𝓝[>] 0) (𝓝 (response μ Δ v f g))) :
    Tendsto (fun a => ∫ σ, |Y a σ| * Real.log (1 + |Y a σ|) ∂ν.val.toMeasure)
      (𝓝[>] 0) atTop :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy.tendsto_score_entropy ν z μ R Δ h v hv hn Y hY hw

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Sparse/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse

open QFTInfra.Foundation MeasureTheory Filter
open scoped Topology

example (ν : CriticalState) :
    ∃ (r : ℝ → ℕ) (W : Weight), IsLocalWeight r W ∧
      (∀ a x, (∫ σ, W a σ x ∂ν.val.toMeasure) = 1) ∧
      (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, ν.val.toMeasure.real {σ | W a σ x ≠ 0} ≤ a ^ 4) ∧
      ∀ ℓ : ℝ × ℝ, Matches ν ℓ r W ∧ Vanishes ν ℓ W :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.exists_sparse_template ν

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Generation/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation

open QFTInfra.Foundation QFTInfra.WightmanAxiom

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧
        ∃ Γ : H ≃ₗᵢ[ℂ] H, GeneratesEvenTheory J Γ M :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation.exists_even_stress_generation ν z μ R Δ h ℓ hD hF T C hC hT

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/OperatorProduct/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct

open QFTInfra.Foundation QFTInfra.WightmanAxiom

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ ForEveryBackground J Δ C :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct.exists_joint_stress_ope ν z μ R Δ h ℓ hD hF T C hC hT

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/PrimaryField/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField

open QFTInfra.Foundation QFTInfra.WightmanAxiom

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ NoHigherSpin J Δ :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField.exists_no_higher_spin_currents ν z μ R Δ h ℓ hD hF T C hC hT

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Ward/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward

open QFTInfra.Foundation QFTInfra.WightmanAxiom

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ ActsOnLocalFields J M Δ :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.exists_local_conformal_ward ν z μ R Δ h ℓ hD hF T C hC hT

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

open QFTInfra.Foundation QFTInfra.WightmanAxiom

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ UniqueLocalTensor J M Δ :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.exists_intrinsic_stress_tensor ν z μ R Δ h ℓ hD hF T C hC hT

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/ThreePoint/Wick/Decomposition/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃! d : ℝ × ℝ, d.1 + d.2 = 32 * Real.pi ^ 2 * C / 3 ∧
      ∀ x y w : Point 2, x ≠ y → x ≠ w → y ≠ w → ∀ A B D : Tensor,
        ofMixed T.kernel ![x, y, w] ![A, B, D] =
          d.1 * scalarTriple x y w A B D + d.2 * majoranaTriple x y w A B D :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition.stress_wick_decomposition ν z μ R Δ h ℓ hD hF T C hC hT

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition

-- QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Challenge.lean
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open QFTInfra.WightmanAxiom (WightmanFamily)
open Filter
open scoped Topology

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.exists_stress_energy_tensor ν z μ R Δ h

example (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    (∀ᶠ n in atTop, 0 < axialSpinCorrelation ν n ∧ 0 < axialSpinCorrelation ν (2 * n) ∧
      0 < shearCorrelation ν n ∧ shearSpinCorrelation ν n ≠ 0) ∧
    Tendsto (latticeDimension ν) atTop (𝓝 Δ) ∧
    Tendsto (latticeStressCoefficient ν) atTop (𝓝 C) :=
  @_root_.QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.tendsto_lattice_stress_coefficient ν z μ R Δ h ℓ hD hF T C hC hT

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

-- QFTModel/Ising3D/StatisticalMechanics/LocalConservation/Scaling/Challenge.lean
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling

open Filter MeasureTheory
open scoped Topology

example (ν : CriticalState)
    {m : ℝ → ℕ} {J : ℝ → Fin 3 → Reading} {S V : ℝ → Finset Site}
    {G : ℝ → Reading} {v : ℝ → Site → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : Tendsto (fun a => a * (m a : ℝ)) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ i, Reads (box (m a)) (J a i)) ∧
      Contact criticalBeta (m a) (divergence (J a)) ∧ Reads (S a) (G a) ∧
      (∀ p, p ∉ V a → v a p = 0) ∧ PhysicalFlat δ a (S a) (v a)) (c : ℝ → ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c a * (∫ σ, response (J a) (G a) (V a) (v a) σ ∂ν.val.toMeasure) = 0 :=
  @_root_.QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling.eventually_relative_translation ν m J S V G v δ hδ hm h c

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling

-- QFTModel/Ising3D/StatisticalMechanics/LocalConservation/Challenge.lean
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation


example {β : ℝ} (hβ : 0 < β) {m : ℕ} {J : Fin 3 → Reading}
    (hJ : ∀ i, Reads (box m) (J i)) (hc : Contact β m (divergence J))
    {S V : Finset Site} {G : Reading} {v : Site → ℝ}
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    ∃ L : ℕ, Contact β L (response J G V v) :=
  @_root_.QFTModel.Ising3D.StatisticalMechanics.LocalConservation.relative_translation_contact β hβ m J hJ hc S V G v hG hv hf

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation

-- QFTModel/Ising3D/StatisticalMechanics/Transfer/Challenge.lean
namespace QFTModel.Ising3D.StatisticalMechanics.Transfer


example {N r : ℕ} [NeZero N] {β h : ℝ} {q : ℂ} {Q : Op (Site N)}
    (hN : 4 * (r + 3) < N) (hβ : β ≠ 0) (hh : h ≠ 0) (hq : q ≠ 0)
    (hQ : LocalSum r Q) (hu : U β h * Q = q • (Q * U β h)) :
    (∃ c : ℂ, Q = c • 1) ∧ (q ≠ 1 → Q = 0) :=
  @_root_.QFTModel.Ising3D.StatisticalMechanics.Transfer.finite_transfer_rigidity N r inferInstance β h q Q hN hβ hh hq hQ hu

end QFTModel.Ising3D.StatisticalMechanics.Transfer

/-! The joint theorem can also be used directly, without first choosing
a magnetic field, a stress tensor, or the calibration constants. -/

#check StressTensor.IsingIII.Assembly.from_critical
#check StressTensor.IsingIII.Assembly.from_limit
#check StressTensor.IsingIII.Assembly.exists_critical

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected challenge import {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let entries : Array (Name × Name) := #[
    (`QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.exists_nonzero_qft_limit,
      `IsingI.Comparator.MagnetizationField),
    (`QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.exists_nonzero_qft_limit_all_tests,
      `IsingI.Comparator.MagnetizationField),
    (`QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.every_subsequential_limit_is_qft,
      `IsingI.Comparator.MagnetizationField),
    (`QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.exists_non_gaussian_qft_limit,
      `IsingI.Comparator.MagnetizationField),
    (`QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.exists_non_gaussian_qft_limit_all_tests,
      `IsingI.Comparator.MagnetizationField),
    (`QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.every_subsequential_limit_is_non_gaussian_qft,
      `IsingI.Comparator.MagnetizationField),
    (`QFTModel.Ising3D.StatisticalMechanics.square_bubble,
      `IsingI.Comparator.StatisticalMechanics),
    (`QFTModel.Ising3D.StatisticalMechanics.four_point_comparison,
      `IsingI.Comparator.StatisticalMechanics),
    (`QFTModel.Ising3D.StatisticalMechanics.fourth_cumulant_gap,
      `IsingI.Comparator.StatisticalMechanics),
    (`QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.exists_unique_cft_limit,
      `UniqueCFT.Comparator.Unique),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow.weak_conformal_ward,
      `StressTensor.IsingIII.WardCharge.Observable.Flow.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template.fixed_template_fluctuation,
      `StressTensor.IsingIII.Covariance.Template.Fixed),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MovingSite.tendsto_moving_moment,
      `StressTensor.IsingIII.Moving.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation.unbounded_cylindrical_response,
      `StressTensor.IsingIII.Deformation.Variation.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.mutually_singular_deformation,
      `StressTensor.IsingIII.Deformation.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy.no_integrable_score,
      `StressTensor.IsingIII.Score.Entropy.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy.tendsto_score_entropy,
      `StressTensor.IsingIII.Score.Entropy.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.exists_sparse_template,
      `StressTensor.IsingIII.Score.Sparse.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation.exists_even_stress_generation,
      `StressTensor.IsingIII.Generation.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct.exists_joint_stress_ope,
      `StressTensor.IsingIII.OPE.Buffered.Observation.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField.exists_no_higher_spin_currents,
      `StressTensor.IsingIII.PrimaryField.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.exists_local_conformal_ward,
      `StressTensor.IsingIII.WardCharge.Observable.Local.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.exists_intrinsic_stress_tensor,
      `StressTensor.IsingIII.FieldIdentity.Intrinsic),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition.stress_wick_decomposition,
      `StressTensor.IsingIII.TTT.Wick.Decomposition),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.exists_stress_energy_tensor,
      `StressTensor.Comparator.Lattice),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.tendsto_lattice_stress_coefficient,
      `StressTensor.Comparator.Measurement),
    (`QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling.eventually_relative_translation,
      `StressTensor.IsingIII.Conservation.Scaling),
    (`QFTModel.Ising3D.StatisticalMechanics.LocalConservation.relative_translation_contact,
      `StressTensor.IsingIII.Conservation.LocalConservation),
    (`QFTModel.Ising3D.StatisticalMechanics.Transfer.finite_transfer_rigidity,
      `StressTensor.IsingIII.Conservation.Transfer),
    (`StressTensor.IsingIII.Assembly.from_critical,
      `StressTensor.IsingIII.Assembly.Main),
    (`StressTensor.IsingIII.Assembly.exists_critical,
      `StressTensor.IsingIII.Assembly.Main),
    (`StressTensor.IsingIII.Assembly.exists_common,
      `StressTensor.IsingIII.Assembly.Realization),
    (`StressTensor.IsingIII.Assembly.continuation_eq,
      `StressTensor.IsingIII.Assembly.Realization),
    (`StressTensor.IsingIII.Assembly.magnetic_limit,
      `StressTensor.IsingIII.Assembly.Lattice),
    (`StressTensor.IsingIII.Assembly.lattice,
      `StressTensor.IsingIII.Assembly.Lattice),
    (`StressTensor.IsingIII.Assembly.common_fields,
      `StressTensor.IsingIII.Assembly.Representation),
    (`StressTensor.IsingIII.Assembly.separated_reading,
      `StressTensor.IsingIII.Assembly.Separated),
    (`StressTensor.IsingIII.Assembly.joint,
      `StressTensor.IsingIII.Assembly.Joint),
    (`StressTensor.IsingIII.Assembly.from_limit,
      `StressTensor.IsingIII.Assembly.Main),
    (`StressTensor.IsingIII.Assembly.assembled,
      `StressTensor.IsingIII.Assembly.Action),
    (`StressTensor.IsingIII.Tilt.original_extension,
      `StressTensor.IsingIII.Tilt.Original.Main),
    (`StressTensor.IsingIII.FieldIdentity.normalized_of_limit,
      `StressTensor.IsingIII.FieldIdentity.Normalization.Main),
    (`QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation.no_signed_measure,
      `StressTensor.IsingIII.Deformation.Variation.Signed),
    (`StressTensor.IsingIII.Score.Sparse.exists_tight_realization,
      `StressTensor.IsingIII.Score.Sparse.Realization),
    (`StressTensor.IsingIII.Covariance.long_wave,
      `StressTensor.IsingIII.Covariance.Response)]
  for (name, expected) in entries do
    let some info := env.find? name | throwError "Missing declaration {name}"
    unless info.isTheorem do throwError "Expected a theorem at {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Unknown source for {name}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == expected do throwError "Unexpected source for {name}: {actual}"
    let some term := info.value? (allowOpaque := true) | throwError "No proof term for {name}"
    if term.hasMVar || term.hasFVar || term.hasSorry then
      throwError "Unresolved proof term for {name}"
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    IO.println s!"Checked {name} in {actual}"
  IO.println "Checked all 29 statement types and 16 further proof terms."
