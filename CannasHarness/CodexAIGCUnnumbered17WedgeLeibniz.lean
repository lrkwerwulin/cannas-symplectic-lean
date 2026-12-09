import CannasHarness.CodexAIGCUnnumbered17IntegratedAdjoint

/-! Cannas da Silva §17.1, PDF107:b001, local analytic expansion
behind the integrated adjoint exercise. -/
set_option autoImplicit false
noncomputable section

open Module Set Equiv TensorProduct
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch17WedgeLeibniz

open Ch17HodgeCovector Ch17HodgeOverlap Ch17IntegratedAdjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n k l : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The Fréchet derivative of the actual normalized wedge is the
pointwise bilinear product rule, before alternating the new slot. -/
theorem fderivWithin_wedgeCAM (b : Basis (Fin n) ℝ E)
    (A : E → AlternatingFiber E k) (B : E → AlternatingFiber E l)
    {s : Set E} {x : E} (hA : DifferentiableWithinAt ℝ A s x)
    (hB : DifferentiableWithinAt ℝ B s x) (hs : UniqueDiffWithinAt ℝ s x) (v : E) :
    fderivWithin ℝ (fun y => wedgeCAM b (A y) (B y)) s x v =
      wedgeCAM b (fderivWithin ℝ A s x v) (B x) + wedgeCAM b (A x) (fderivWithin ℝ B s x v) := by
  let W : AlternatingFiber E k →L[ℝ] AlternatingFiber E l →L[ℝ] AlternatingFiber E (k+l) :=
    wedgeCAMCLM b
  have h := ContinuousLinearMap.fderivWithin_of_bilinear
    (𝕜 := ℝ) (E := AlternatingFiber E k) (F := AlternatingFiber E l)
    (G := AlternatingFiber E (k+l)) (G' := E) W hA hB hs
  have hv := DFunLike.congr_fun h v
  change _ = W (A x) (fderivWithin ℝ B s x v) + W (fderivWithin ℝ A s x v) (B x) at hv
  simpa only [W, wedgeCAMCLM_apply, add_comm] using hv

/-- Full signed insertion formula in arbitrary degrees. The remaining
graded Leibniz step is a finite shuffle reindexing, not calculus. -/
theorem extDerivWithin_wedgeCAM_apply (b : Basis (Fin n) ℝ E)
    (A : E → AlternatingFiber E k) (B : E → AlternatingFiber E l)
    {s : Set E} {x : E} (hA : DifferentiableWithinAt ℝ A s x)
    (hB : DifferentiableWithinAt ℝ B s x) (hs : UniqueDiffWithinAt ℝ s x)
    (v : Fin ((k+l)+1) → E) :
    extDerivWithin (fun y => wedgeCAM b (A y) (B y)) s x v =
      ∑ i : Fin ((k+l)+1), (-1 : ℤ)^i.val •
        ((wedgeCAM b (fderivWithin ℝ A s x (v i)) (B x)) (i.removeNth v) +
         (wedgeCAM b (A x) (fderivWithin ℝ B s x (v i))) (i.removeNth v)) := by
  rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fderivWithin_wedgeCAM b A B hA hB hs, ContinuousAlternatingMap.add_apply]

/-- For zero or one argument overall, the shuffle quotient has exactly
one term, so the normalized wedge is literally the scalar product of
the two restrictions. -/
theorem wedgeCAM_apply_of_subsingleton_slots (b : Basis (Fin n) ℝ E)
    [Subsingleton (Fin k ⊕ Fin l)] (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (v : Fin (k+l) → E) :
    wedgeCAM b A B v = A (v ∘ Fin.castAdd l) * B (v ∘ Fin.natAdd k) := by
  classical
  rw [wedgeCAM_apply, AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply]
  let σ : Perm.ModSumCongr (Fin k) (Fin l) := Quotient.mk'' (1 : Perm (Fin k ⊕ Fin l))
  letI : Subsingleton (Perm (Fin k ⊕ Fin l)) :=
    ⟨fun f g => Equiv.ext (fun i => Subsingleton.elim _ _)⟩
  letI : Subsingleton (Perm.ModSumCongr (Fin k) (Fin l)) :=
    ⟨fun a c => Quotient.inductionOn₂' a c (fun f g => congrArg Quotient.mk'' (Subsingleton.elim f g))⟩
  rw [Finset.sum_eq_single σ]
  · change (LinearMap.mul' ℝ ℝ) ((AlternatingMap.domCoprod.summand A.toAlternatingMap
      B.toAlternatingMap (Quotient.mk'' (1 : Perm (Fin k ⊕ Fin l)))) (v ∘ finSumFinEquiv)) = _
    rw [AlternatingMap.domCoprod.summand_mk'']
    simp only [map_one, one_smul, MultilinearMap.domDomCongr_apply, Perm.one_apply,
      MultilinearMap.domCoprod_apply, LinearMap.mul'_apply]
    rfl
  · intro τ _ h
    exact (h (Subsingleton.elim _ _)).elim
  · exact fun h => (h (Finset.mem_univ _)).elim

private instance wedgeSubsingleton00 : Subsingleton (Fin 0 ⊕ Fin 0) :=
  ⟨fun x => Sum.elim Fin.elim0 Fin.elim0 x⟩
private instance wedgeSubsingleton10 : Subsingleton (Fin 1 ⊕ Fin 0) :=
  ⟨fun x y => by
    rcases x with i | i
    · rcases y with j | j
      · rw [Subsingleton.elim i j]
      · exact Fin.elim0 j
    · exact Fin.elim0 i⟩
private instance wedgeSubsingleton01 : Subsingleton (Fin 0 ⊕ Fin 1) :=
  ⟨fun x y => by
    rcases x with i | i
    · exact Fin.elim0 i
    · rcases y with j | j
      · exact Fin.elim0 j
      · rw [Subsingleton.elim i j]⟩

omit [FiniteDimensional ℝ E] in
private theorem extDerivWithin_zero_apply (A : E → AlternatingFiber E 0) (s : Set E) (x : E)
    (v : Fin 1 → E) :
    extDerivWithin A s x v = fderivWithin ℝ A s x (v 0) (fun i => Fin.elim0 i) := by
  rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Full actual Leibniz rule for two zero-forms, pointwise in any open
model. The unequal natural degree expressions are definitionally equal. -/
theorem extDerivWithin_zeroWedge (b : Basis (Fin n) ℝ E)
    (A B : E → AlternatingFiber E 0) {s : Set E} {x : E}
    (hA : DifferentiableWithinAt ℝ A s x) (hB : DifferentiableWithinAt ℝ B s x)
    (hs : UniqueDiffWithinAt ℝ s x) :
    extDerivWithin (fun y => wedgeCAM b (A y) (B y)) s x =
      wedgeCAM b (extDerivWithin A s x) (B x) + wedgeCAM b (A x) (extDerivWithin B s x) := by
  letI : Subsingleton (Fin (0+1) ⊕ Fin 0) := wedgeSubsingleton10
  letI : Subsingleton (Fin 0 ⊕ Fin (0+1)) := wedgeSubsingleton01
  ext v
  rw [extDerivWithin_wedgeCAM_apply b A B hA hB hs, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul, ContinuousAlternatingMap.add_apply]
  rw [wedgeCAM_apply_of_subsingleton_slots, wedgeCAM_apply_of_subsingleton_slots,
    wedgeCAM_apply_of_subsingleton_slots, wedgeCAM_apply_of_subsingleton_slots]
  rw [extDerivWithin_zero_apply, extDerivWithin_zero_apply]
  simp only [Function.comp_apply]
  have hcoord₁ : (Fin.castAdd 0 (0 : Fin (0+1))) = (0 : Fin (0+0+1)) := Fin.ext (by decide)
  have hcoord₂ : (Fin.natAdd 0 (0 : Fin (0+1))) = (0 : Fin (0+0+1)) := Fin.ext (by decide)
  rw [hcoord₁, hcoord₂]
  have he (v w : Fin 0 → E) : v = w := funext (fun i => Fin.elim0 i)
  congr 1
  · congr 1 <;> exact congrArg _ (he _ _)
  · congr 1 <;> exact congrArg _ (he _ _)

#print axioms fderivWithin_wedgeCAM
#print axioms extDerivWithin_wedgeCAM_apply
#print axioms wedgeCAM_apply_of_subsingleton_slots
#print axioms extDerivWithin_zeroWedge


section OneDimensional

open Ch17ManifoldHodgeLaplacian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual compact-manifold adjoint argument needs top-degree
Leibniz only in this one possible pair of degrees when n=1. Proved here
for every smooth real one-dimensional atlas. -/
theorem topGradedLeibniz_one (b : Basis (Fin 1) ℝ E) : TopGradedLeibniz (M := M) b := by
  intro k l h A B hA hB
  have hk : k = 0 := by omega
  have hl : l = 0 := by omega
  subst k
  subst l
  simp only [pow_zero, one_smul]
  change (formWedge b A B).exteriorDerivative =
    formWedge b A.exteriorDerivative B + formWedge b A B.exteriorDerivative
  apply form_eq_of_inChart
  intro p y hy
  rw [realExteriorDerivative_inChart _ (formWedge_isSmooth b A B hA hB) p hy,
    extDerivWithin_congr' (fun z _ => formWedge_inChart b A B p z) hy]
  let s := (chartAt E p).target
  have hA' : DifferentiableWithinAt ℝ (Form.inChart A p) s y :=
    (hA p).differentiableOn (by simp) y hy
  have hB' : DifferentiableWithinAt ℝ (Form.inChart B p) s y :=
    (hB p).differentiableOn (by simp) y hy
  have hs : UniqueDiffWithinAt ℝ s y := (chartAt E p).open_target.uniqueDiffOn y hy
  rw [extDerivWithin_zeroWedge b _ _ hA' hB' hs]
  change _ = Form.inChart (formWedge b A.exteriorDerivative B) p y +
    Form.inChart (formWedge b A B.exteriorDerivative) p y
  rw [formWedge_inChart, formWedge_inChart, realExteriorDerivative_inChart _ hA p hy,
    realExteriorDerivative_inChart _ hB p hy]

/-- In dimension one the actual adjoint requires only the linear
top-form integration and Stokes hypotheses, not a Leibniz premise. -/
theorem integratedHodgePairing_adjoint_one (b : Basis (Fin 1) ℝ E) (ho : PositiveAtlas b M)
    (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (I : TopFormIntegral E M 1) (hI : VanishesOnExactTop I)
    (A : Form E M 0) (B : Form E M 1) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    integratedHodgePairing b (show (0+1)+0=1 by decide) g I A.exteriorDerivative B =
      integratedHodgePairing b (show 0+(0+1)=1 by decide) g I A
        (manifoldMetricCodifferential b (show 0+1≤1 by decide) g B) :=
  integratedHodgePairing_adjoint b ho (k := 0) (l := 0) (by decide) g hg I hI
    (topGradedLeibniz_one b) A B hA hB

#print axioms topGradedLeibniz_one
#print axioms integratedHodgePairing_adjoint_one

end OneDimensional

end CannasHarness.Smooth.Ch17WedgeLeibniz
