module

public import OSReconstruction.Specification
public import QFTInfra.OsterwalderSchraderAxiom.LinearGrowth
public import QFTInfra.WightmanAxiom.LinearGrowth

@[expose] public section

noncomputable section
namespace QFTInfra.WickRotationReconstruction
open Foundation OsterwalderSchraderAxiom OSReconstruction
variable {d n : ℕ}

private theorem flat_eq (f : Test d n) :
    ZeroDiagonalSchwartz.ofClassical f = flatOrZero f := by
  classical
  by_cases h : VanishesToInfiniteOrderOnCoincidence f
  · have h' : VanishesOnDiagonal f := h
    simp [ZeroDiagonalSchwartz.ofClassical, flatOrZero, h, h']
    rfl
  · have h' : ¬VanishesOnDiagonal f := h
    simp [ZeroDiagonalSchwartz.ofClassical, flatOrZero, h, h']
    rfl

def toOS [NeZero d] (E : OS d E2.InteriorPositiveTime E4.Schwartz) :
    OsterwalderSchraderAxioms d where
  S := E.S
  E0_tempered := E.E0_tempered
  E0_linear := E.E0_linear
  E0_reality := E.E0_reality
  E1_translation_invariant := E.E1_translation_invariant
  E1_rotation_invariant := E.E1_rotation_invariant
  E2_reflection_positive := by
    intro F hF
    have e := E.E2_reflection_positive ⟨F.funcs, F.bound, F.bound_spec⟩ hF
      (fun n m => SchwartzNPoint.osConjTensorProduct (F.funcs n) (F.funcs m))
      (fun _ _ _ => rfl)
    simpa only [OSInnerProduct, osInnerProduct, flat_eq] using e
  E3_symmetric := E.E3_symmetric
  E4_cluster := E.E4_cluster

def ofOS [NeZero d] (A : OsterwalderSchraderAxioms d) :
    OS d E2.InteriorPositiveTime E4.Schwartz where
  S := A.S
  E0_tempered := A.E0_tempered
  E0_linear := A.E0_linear
  E0_reality := A.E0_reality
  E1_translation_invariant := A.E1_translation_invariant
  E1_rotation_invariant := A.E1_rotation_invariant
  E2_reflection_positive := by
    intro F hF H hH
    have heq : H = fun n m => SchwartzNPoint.osConjTensorProduct (F.funcs n) (F.funcs m) := by
      funext n m
      ext x
      exact hH n m x
    subst H
    have e := A.E2_reflection_positive ⟨F.funcs, F.bound, F.bound_spec⟩ hF
    simpa only [OSInnerProduct, osInnerProduct, flat_eq] using e
  E3_symmetric := A.E3_symmetric
  E4_cluster := A.E4_cluster

private theorem basis_eq (j : Fin (n * (d + 1))) :
    (flattenCLEquivReal n (d + 1)).symm (Pi.single j 1) =
      Pi.single (finProdFinEquiv.symm j).1 (Pi.single (finProdFinEquiv.symm j).2 1) := by
  funext i μ
  change (Pi.single j (1 : ℝ) : Fin (n * (d + 1)) → ℝ) (finProdFinEquiv (i, μ)) = _
  simp only [Pi.single_apply, ← finProdFinEquiv.eq_symm_apply]
  generalize finProdFinEquiv.symm j = p
  obtain ⟨a, b⟩ := p
  by_cases e : i = a <;> simp [Pi.single_apply, e]

private theorem weight_eq (x : Fin (n * (d + 1)) → ℝ) :
    osiiCoordinateWeight x = Real.sqrt (1 + ∑ i, ∑ μ, (flattenCLEquivReal n (d + 1)).symm x i μ ^ 2) := by
  unfold osiiCoordinateWeight
  rw [← Equiv.sum_comp (@finProdFinEquiv n (d + 1)), Fintype.sum_prod_type]
  rfl

private theorem jet_eq (f : Test d n) (r : ℕ) (x : Fin (n * (d + 1)) → ℝ) (b : ℕ)
    (c : Fin b → Fin (n * (d + 1))) :
    osiiCoordinateJetValue r (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flattenCLEquivReal n (d + 1)).symm f) x b c =
    let y := (flattenCLEquivReal n (d + 1)).symm x
    Real.sqrt (1 + ∑ i, ∑ μ, y i μ ^ 2) ^ r *
      ‖iteratedFDeriv ℝ b (f : Config d n → ℂ) y
        (fun i => Pi.single (finProdFinEquiv.symm (c i)).1
          (Pi.single (finProdFinEquiv.symm (c i)).2 1))‖ := by
  let T := (flattenCLEquivReal n (d + 1)).symm.toContinuousLinearMap
  have h := T.iteratedFDeriv_comp_right (f.smooth b) x (i := b) (by exact le_rfl)
  unfold osiiCoordinateJetValue
  rw [weight_eq]
  change _ * ‖iteratedFDeriv ℝ b ((f : Config d n → ℂ) ∘ T) x (fun i => Pi.single (c i) 1)‖ = _
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [T, ContinuousLinearEquiv.coe_coe, basis_eq]

/-- Flattening is a bijection on configurations and on every list of derivative directions. -/
theorem seminorm_eq (r : ℕ) (f : Test d n) :
    osiiOriginalNPointSeminorm d n r f = growthSeminorm r f := by
  unfold osiiOriginalNPointSeminorm osiiOriginalSeminorm growthSeminorm
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨x, b, hb, c, h⟩
    exact ⟨(flattenCLEquivReal n (d + 1)).symm x, b, hb, finProdFinEquiv.symm ∘ c,
      h.trans (jet_eq f r x b c)⟩
  · rintro ⟨y, b, hb, c, h⟩
    refine ⟨flattenCLEquivReal n (d + 1) y, b, hb, finProdFinEquiv ∘ c, ?_⟩
    rw [jet_eq]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h

end QFTInfra.WickRotationReconstruction
end
