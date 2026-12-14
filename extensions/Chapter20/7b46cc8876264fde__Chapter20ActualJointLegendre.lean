import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
The base-dependent Legendre map in Cannas da Silva, §20.3, PDF page 131,
printed page 123, blocks b001–b002. A full coordinate model is used here.
Fiber bijectivity and invertibility of the velocity Hessian are explicit inputs;
no positivity-to-surjectivity result or global manifold gluing is used.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

noncomputable section

namespace CannasHarness.Chapter20ActualJointLegendre

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Covector (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

/-- The actual momentum coordinate in the book: the derivative with the base held fixed. -/
def momentum (F : X × V → ℝ) (z : X × V) : Covector V :=
  fderiv ℝ (fun v => F (z.1, v)) z.2

def legendre (F : X × V → ℝ) (z : X × V) : X × Covector V :=
  (z.1, momentum F z)

theorem momentum_eq_total_restriction (F : X × V → ℝ) (z : X × V)
    (hf : DifferentiableAt ℝ F z) :
    momentum F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ X V) := by
  have hS : HasFDerivAt (fun v : V => (z.1, v))
      (ContinuousLinearMap.inr ℝ X V) z.2 := by
    have h0 : HasFDerivAt (fun _ : V => z.1) (0 : V →L[ℝ] X) z.2 :=
      hasFDerivAt_const z.1 z.2
    have hi : HasFDerivAt (fun v : V => v) (ContinuousLinearMap.id ℝ V) z.2 :=
      hasFDerivAt_id z.2
    simpa [ContinuousLinearMap.inr] using h0.prodMk hi
  exact (hf.hasFDerivAt.comp z.2 hS).fderiv

theorem momentum_smooth (F : X × V → ℝ) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (momentum F) := by
  let C : ((X × V) →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (X × V) ℝ).flip (ContinuousLinearMap.inr ℝ X V)
  have hEq : momentum F = fun z => C (fderiv ℝ F z) := by
    funext z
    exact momentum_eq_total_restriction F z (hf.differentiable (by simp) z)
  rw [hEq]
  exact C.contDiff.comp (hf.fderiv_right (by simp))

theorem legendre_smooth (F : X × V → ℝ) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (legendre F) :=
  contDiff_fst.prodMk (momentum_smooth F hf)

/-- The joint derivative is block triangular, not diagonal: the base block
of the momentum may be nonzero. Its inverse subtracts that block first. -/
def triangular (C : (X × V) →L[ℝ] Covector V) (B : V ≃L[ℝ] Covector V)
    (hB : C.comp (ContinuousLinearMap.inr ℝ X V) = B.toContinuousLinearMap) :
    (X × V) ≃L[ℝ] (X × Covector V) := by
  let A := C.comp (ContinuousLinearMap.inl ℝ X V)
  let U := (ContinuousLinearMap.fst ℝ X V).prod C
  let R : (X × Covector V) →L[ℝ] X × V :=
    (ContinuousLinearMap.fst ℝ X (Covector V)).prod
      (B.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ X (Covector V) -
          A.comp (ContinuousLinearMap.fst ℝ X (Covector V))))
  have hsplit (x : X) (v : V) : C (x, v) = A x + B v := by
    have h0 := congrArg (fun L : V →L[ℝ] Covector V => L v) hB
    change C (0, v) = B v at h0
    change C (x, v) = C (x, (0 : V)) + B v
    rw [← h0, ← map_add]
    simp
  exact
    { toLinearEquiv :=
        { toLinearMap := U.toLinearMap
          invFun := R
          left_inv := by
            rintro ⟨x,v⟩
            change (x, B.symm (C (x, v) - A x)) = (x, v)
            simp [hsplit]
          right_inv := by
            rintro ⟨x,p⟩
            change (x, C (x, B.symm (p - A x))) = (x, p)
            simp [hsplit] }
      continuous_toFun := U.continuous
      continuous_invFun := R.continuous }

theorem hasFDerivAt_legendre_triangular (F : X × V → ℝ) (z : X × V)
    (hf : ContDiff ℝ ∞ F)
    (B : V ≃L[ℝ] Covector V)
    (hB : fderiv ℝ (fun v : V => momentum F (z.1, v)) z.2 = B.toContinuousLinearMap) :
    ∃ T : (X × V) ≃L[ℝ] (X × Covector V),
      HasFDerivAt (legendre F) T.toContinuousLinearMap z := by
  let C := fderiv ℝ (momentum F) z
  have hm : HasFDerivAt (momentum F) C z :=
    ((momentum_smooth F hf).differentiable (by simp) z).hasFDerivAt
  have hS : HasFDerivAt (fun v : V => (z.1, v))
      (ContinuousLinearMap.inr ℝ X V) z.2 := by
    have h0 : HasFDerivAt (fun _ : V => z.1) (0 : V →L[ℝ] X) z.2 :=
      hasFDerivAt_const z.1 z.2
    have hi : HasFDerivAt (fun v : V => v) (ContinuousLinearMap.id ℝ V) z.2 :=
      hasFDerivAt_id z.2
    simpa [ContinuousLinearMap.inr] using h0.prodMk hi
  have hSl : HasFDerivAt (fun v : V => momentum F (z.1, v))
      (C.comp (ContinuousLinearMap.inr ℝ X V)) z.2 := by
    simpa only [Function.comp_def] using hm.comp z.2 hS
  have hblk : C.comp (ContinuousLinearMap.inr ℝ X V) = B.toContinuousLinearMap :=
    hSl.fderiv.symm.trans hB
  exact ⟨triangular C B hblk, (ContinuousLinearMap.fst ℝ X V).hasFDerivAt.prodMk hm⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem legendre_bijective (F : X × V → ℝ)
    (hb : ∀ x : X, Function.Bijective (fun v : V => momentum F (x, v))) :
    Function.Bijective (legendre F) := by
  constructor
  · rintro ⟨x,v⟩ ⟨y,w⟩ H
    have hxy : x = y := congrArg Prod.fst H
    subst y
    exact congrArg (fun u => (x,u)) ((hb x).1 (congrArg Prod.snd H))
  · rintro ⟨x,p⟩
    obtain ⟨v, hv⟩ := (hb x).2 p
    exact ⟨(x,v), Prod.ext rfl hv⟩

def legendreEquiv (F : X × V → ℝ)
    (hb : ∀ x : X, Function.Bijective (fun v : V => momentum F (x, v))) :
    (X × V) ≃ (X × Covector V) :=
  Equiv.ofBijective (legendre F) (legendre_bijective F hb)

/-- Global inverse on this coordinate product; each point is certified via the
local IFT and injectivity of the actual forward momentum map. -/
theorem legendre_inverse_smooth [CompleteSpace X] [CompleteSpace V]
    (F : X × V → ℝ) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x : X, Function.Bijective (fun v : V => momentum F (x, v)))
    (hnd : ∀ z : X × V, ∃ B : V ≃L[ℝ] Covector V,
      fderiv ℝ (fun v : V => momentum F (z.1, v)) z.2 = B.toContinuousLinearMap) :
    ContDiff ℝ ∞ (legendreEquiv F hb).symm := by
  let e := legendreEquiv F hb
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let z := e.symm y
  obtain ⟨B, hB⟩ := hnd z
  obtain ⟨T, hT⟩ := hasFDerivAt_legendre_triangular F z hf B hB
  have hh : ContDiffAt ℝ ∞ (legendre F) z := (legendre_smooth F hf).contDiffAt
  let E := hh.toOpenPartialHomeomorph (legendre F) hT (by simp)
  have hy : y = legendre F z := (e.apply_symm_apply y).symm
  have hyE : y ∈ E.target := hy ▸ hh.image_mem_toOpenPartialHomeomorph_target hT (by simp)
  have hi : ContDiffAt ℝ ∞ (E.symm : X × Covector V → X × V) y := by
    rw [hy]
    exact hh.to_localInverse hT (by simp)
  refine hi.congr_of_eventuallyEq ?_
  filter_upwards [E.open_target.mem_nhds hyE] with u hu
  apply e.injective
  exact (e.apply_symm_apply u).trans (E.right_inv hu).symm

/-- The Hamiltonian of the book, on the very same actual inverse, before
differentiating the infimum expression. -/
def hamiltonian (F : X × V → ℝ)
    (hb : ∀ x : X, Function.Bijective (fun v : V => momentum F (x, v)))
    (z : X × Covector V) : ℝ :=
  z.2 ((legendreEquiv F hb).symm z).2 - F ((legendreEquiv F hb).symm z)

theorem hamiltonian_smooth [CompleteSpace X] [CompleteSpace V]
    (F : X × V → ℝ) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x : X, Function.Bijective (fun v : V => momentum F (x, v)))
    (hnd : ∀ z : X × V, ∃ B : V ≃L[ℝ] Covector V,
      fderiv ℝ (fun v : V => momentum F (z.1, v)) z.2 = B.toContinuousLinearMap) :
    ContDiff ℝ ∞ (hamiltonian F hb) := by
  have hL := legendre_inverse_smooth F hf hb hnd
  exact (contDiff_snd.clm_apply (contDiff_snd.comp hL)).sub (hf.comp hL)

#print axioms momentum_eq_total_restriction
#print axioms momentum_smooth
#print axioms hasFDerivAt_legendre_triangular
#print axioms legendre_bijective
#print axioms legendre_inverse_smooth
#print axioms hamiltonian_smooth

end CannasHarness.Chapter20ActualJointLegendre
