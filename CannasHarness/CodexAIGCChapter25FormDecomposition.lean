import CannasHarness.CodexAIGCChapter25ConnectionSplitting

/-! Cannas §25.2, PDF165:b003–004 (printed p.157):
the actual degree-one and degree-two splitting formulas on the tangent
bundle, for the horizontal projector of a genuine connection form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine

variable {D G E M W : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

def connectionVerticalProjection (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (p : M) : E →L[ℝ] E := (fundamentalCLM ψ p).comp (A.val p)

theorem connectionVertical_add_horizontal (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (p : M) : connectionVerticalProjection ψ A p + horizontalProjection ψ A.val p =
      ContinuousLinearMap.id ℝ E := by
  change connectionVerticalProjection ψ A p + (_ - connectionVerticalProjection ψ A p) = _
  abel

theorem connection_oneForm_split (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (p : M) (a : E →L[ℝ] W) :
    a = a.comp (connectionVerticalProjection ψ A p) + a.comp (horizontalProjection ψ A.val p) := by
  ext v
  change a v = a (connectionVerticalProjection ψ A p v) + a (horizontalProjection ψ A.val p v)
  rw [← map_add]
  exact congrArg a (DFunLike.congr_fun (connectionVertical_add_horizontal ψ A p) v).symm

def connectionTwoFormMixed (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (p : M) (a : E [⋀^Fin 2]→L[ℝ] W) : E [⋀^Fin 2]→L[ℝ] W :=
  a - a.compContinuousLinearMap (connectionVerticalProjection ψ A p) -
    a.compContinuousLinearMap (horizontalProjection ψ A.val p)

theorem connection_twoForm_split (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (p : M) (a : E [⋀^Fin 2]→L[ℝ] W) :
    a = a.compContinuousLinearMap (connectionVerticalProjection ψ A p) +
        connectionTwoFormMixed ψ A p a +
        a.compContinuousLinearMap (horizontalProjection ψ A.val p) := by
  unfold connectionTwoFormMixed
  abel

theorem connection_twoForm_mixed_eval (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (p : M) (a : E [⋀^Fin 2]→L[ℝ] W) (u v : E) :
    connectionTwoFormMixed ψ A p a ![u,v] =
      a ![connectionVerticalProjection ψ A p u, horizontalProjection ψ A.val p v] +
      a ![horizontalProjection ψ A.val p u, connectionVerticalProjection ψ A p v] := by
  let V := connectionVerticalProjection ψ A p
  let H := horizontalProjection ψ A.val p
  have hsum (w : E) : V w + H w = w :=
    DFunLike.congr_fun (connectionVertical_add_horizontal ψ A p) w
  have hdecomp : a ![u,v] = a ![V u,V v] + a ![V u,H v] +
      (a ![H u,V v] + a ![H u,H v]) := by
    conv_lhs => rw [← hsum u, ← hsum v]
    rw [show (![V u + H u, V v + H v] : Fin 2 → E) =
        Function.update ![V u, V v + H v] 0 (V u + H u) by ext i; fin_cases i <;> simp,
      a.map_update_add]
    have split (x : E) : a ![x,V v + H v] = a ![x,V v] + a ![x,H v] := by
      rw [show (![x,V v + H v] : Fin 2 → E) =
        Function.update ![x,V v] 1 (V v + H v) by ext i; fin_cases i <;> simp,
        a.map_update_add]
      congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> simp
    have hfirst (x : E) :
      Function.update ![V u,V v + H v] (0 : Fin 2) x = ![x,V v + H v] := by
      ext i
      fin_cases i <;> simp
    rw [hfirst, hfirst, split, split]
  change a ![u,v] - a (V ∘ ![u,v]) - a (H ∘ ![u,v]) = _
  have hV : V ∘ ![u,v] = ![V u,V v] := by ext i; fin_cases i <;> rfl
  have hH : H ∘ ![u,v] = ![H u,H v] := by ext i; fin_cases i <;> rfl
  rw [hV,hH,hdecomp]
  abel

theorem connectionForm_comp_horizontal_eq_zero
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) :
    (show E →L[ℝ] D from A.val p).comp (horizontalProjection ψ A.val p) = 0 := by
  ext v
  change A.val p (horizontalProjection ψ A.val p v) = (0 : D)
  rw [horizontalProjection_apply, map_sub, A.property.vertical, sub_self]

theorem connection_exteriorDerivative_split
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) :
    exteriorDerivative A.val p =
      (exteriorDerivative A.val p).compContinuousLinearMap (connectionVerticalProjection ψ A p) +
      connectionTwoFormMixed ψ A p (exteriorDerivative A.val p) + curvature ψ A.val p :=
  connection_twoForm_split ψ A p (exteriorDerivative A.val p)

#print axioms connectionForm_comp_horizontal_eq_zero
#print axioms connection_exteriorDerivative_split
#print axioms connection_oneForm_split
#print axioms connection_twoForm_split
#print axioms connection_twoForm_mixed_eval
end CannasHarness.Smooth.Ch25Curvature
