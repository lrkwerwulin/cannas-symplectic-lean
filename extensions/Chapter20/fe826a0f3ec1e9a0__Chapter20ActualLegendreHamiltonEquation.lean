import CannasHarness.Chapter20ActualJointLegendre
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Cannas da Silva §20.3, PDF131 p.123 b004–b005 and PDF132 p.124 b001.
The differential cancellation is for the exact same jointly inverted Legendre
map and Hamiltonian. The canonical equation is local to a full native coordinate
product; this file does not glue manifold charts or construct curves.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

noncomputable section

namespace CannasHarness.Chapter20ActualLegendreHamiltonEquation

open CannasHarness.Chapter20ActualJointLegendre

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual horizontal (position) derivative with velocity held fixed. -/
def positionCovector (F : X × V → ℝ) (z : X × V) : Covector X :=
  fderiv ℝ (fun x => F (x, z.2)) z.1

theorem position_eq_total_restriction (F : X × V → ℝ) (z : X × V)
    (hf : DifferentiableAt ℝ F z) :
    positionCovector F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X V) := by
  have h0 : HasFDerivAt (fun _ : X => z.2) (0 : X →L[ℝ] V) z.1 :=
    hasFDerivAt_const z.2 z.1
  have hi : HasFDerivAt (fun x : X => x) (ContinuousLinearMap.id ℝ X) z.1 :=
    hasFDerivAt_id z.1
  have hS : HasFDerivAt (fun x : X => (x, z.2)) (ContinuousLinearMap.inl ℝ X V) z.1 := by
    simpa [ContinuousLinearMap.inl] using hi.prodMk h0
  exact (hf.hasFDerivAt.comp z.1 hS).fderiv

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Position and momentum of the same exact inverse. -/
theorem inverse_coordinate_identities (F : X × V → ℝ)
    (hb : ∀ x : X, Function.Bijective (fun v : V => momentum F (x,v)))
    (p : X × Covector V) :
    ((legendreEquiv F hb).symm p).1 = p.1 ∧
      momentum F ((legendreEquiv F hb).symm p) = p.2 := by
  have he : legendre F ((legendreEquiv F hb).symm p) = p :=
    (legendreEquiv F hb).apply_symm_apply p
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- Differential with the printed sign and literal velocity paired with δξ. -/
def signedDifferential (F : X × V → ℝ) (z : X × V) :
    (X × Covector V) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ z.2).comp (ContinuousLinearMap.snd ℝ X (Covector V)) -
    (positionCovector F z).comp (ContinuousLinearMap.fst ℝ X (Covector V))

theorem signedDifferential_apply (F : X × V → ℝ) (z : X × V) (u : X × Covector V) :
    signedDifferential F z u = u.2 z.2 - positionCovector F z u.1 := rfl

/-- Differentiate ξ(v(x,ξ))−F(x,v(x,ξ)); all derivatives of the inverse velocity cancel. -/
theorem hamiltonian_hasFDerivAt [CompleteSpace X] [CompleteSpace V]
    (F : X × V → ℝ) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x : X, Function.Bijective (fun v : V => momentum F (x,v)))
    (hnd : ∀ z : X × V, ∃ B : V ≃L[ℝ] Covector V,
      fderiv ℝ (fun v : V => momentum F (z.1,v)) z.2 = B.toContinuousLinearMap)
    (p : X × Covector V) :
    HasFDerivAt (hamiltonian F hb) (signedDifferential F ((legendreEquiv F hb).symm p)) p := by
  let velocity : X × Covector V → V := fun u => ((legendreEquiv F hb).symm u).2
  let z : X × V := (legendreEquiv F hb).symm p
  let DV : (X × Covector V) →L[ℝ] V := fderiv ℝ velocity p
  let DF : (X × V) →L[ℝ] ℝ := fderiv ℝ F z
  let D₁ := ContinuousLinearMap.fst ℝ X (Covector V)
  let D₂ := ContinuousLinearMap.snd ℝ X (Covector V)
  have hvSmooth : ContDiff ℝ ∞ velocity :=
    contDiff_snd.comp (legendre_inverse_smooth F hf hb hnd)
  have hv : HasFDerivAt velocity DV p :=
    (hvSmooth.differentiable (by simp) p).hasFDerivAt
  have hvz : (p.1, velocity p) = z :=
    Prod.ext (inverse_coordinate_identities F hb p).1.symm rfl
  have hF : HasFDerivAt F DF (p.1, velocity p) := by
    rw [hvz]
    exact (hf.differentiable (by simp) z).hasFDerivAt
  have hG : HasFDerivAt (fun u : X × Covector V => F (u.1, velocity u))
      (DF.comp (D₁.prod DV)) p := by
    change HasFDerivAt (F ∘ fun u => (D₁ u, velocity u)) (DF.comp (D₁.prod DV)) p
    exact hF.comp p (D₁.hasFDerivAt.prodMk hv)
  have hP : HasFDerivAt (fun u : X × Covector V => u.2 (velocity u))
      (p.2.comp DV + D₂.flip (velocity p)) p :=
    D₂.hasFDerivAt.clm_apply hv
  have hfEq : hamiltonian F hb =
      fun u : X × Covector V => u.2 (velocity u) - F (u.1, velocity u) := by
    funext u
    have hh : (u.1, velocity u) = (legendreEquiv F hb).symm u :=
      Prod.ext (inverse_coordinate_identities F hb u).1.symm rfl
    change u.2 (velocity u) - F ((legendreEquiv F hb).symm u) =
      u.2 (velocity u) - F (u.1, velocity u)
    rw [hh]
  have hm : momentum F z = p.2 := (inverse_coordinate_identities F hb p).2
  have hV := momentum_eq_total_restriction F z (hf.differentiable (by simp) z)
  have hX := position_eq_total_restriction F z (hf.differentiable (by simp) z)
  have hcalc : p.2.comp DV + D₂.flip (velocity p) - DF.comp (D₁.prod DV) =
      signedDifferential F z := by
    apply ContinuousLinearMap.ext
    intro u
    change p.2 (DV u) + u.2 (velocity p) - DF (u.1, DV u) =
      u.2 z.2 - positionCovector F z u.1
    have hsplit : DF (u.1, DV u) = DF (u.1, 0) + DF (0, DV u) := by
      rw [← map_add]
      simp
    have hx : positionCovector F z u.1 = DF (u.1, 0) :=
      congrArg (fun g : Covector X => g u.1) hX
    have hy : p.2 (DV u) = DF (0, DV u) :=
      congrArg (fun g : Covector V => g (DV u)) (hm.symm.trans hV)
    rw [hsplit, ← hx, ← hy]
    change p.2 (DV u) + u.2 z.2 - (positionCovector F z u.1 + p.2 (DV u)) =
      u.2 z.2 - positionCovector F z u.1
    ring
  rw [hfEq, ← hcalc]
  exact hP.sub hG

/-- The two printed partials: δξ sees the original velocity and δx sees −d_x F. -/
theorem hamiltonian_partials_at_legendre [CompleteSpace X] [CompleteSpace V]
    (F : X × V → ℝ) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x : X, Function.Bijective (fun v : V => momentum F (x,v)))
    (hnd : ∀ z : X × V, ∃ B : V ≃L[ℝ] Covector V,
      fderiv ℝ (fun v : V => momentum F (z.1,v)) z.2 = B.toContinuousLinearMap)
    (z : X × V) (dx : X) (dξ : Covector V) :
    (fderiv ℝ (hamiltonian F hb) (legendre F z)) (dx, 0) =
        -positionCovector F z dx ∧
      (fderiv ℝ (hamiltonian F hb) (legendre F z)) (0, dξ) = dξ z.2 := by
  have h := (hamiltonian_hasFDerivAt F hf hb hnd (legendre F z)).fderiv
  have hInv : (legendreEquiv F hb).symm (legendre F z) = z :=
    (legendreEquiv F hb).symm_apply_apply z
  rw [h, hInv]
  simp [signedDifferential_apply]

section FinitePhase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Literal cotangent (−d tautological) in the canonical coordinate product,
ω((dq,dξ),(δq,δξ)) = δξ(dq)−dξ(δq). -/
def canonicalPair (u w : E × Covector E) : ℝ :=
  w.2 u.1 - u.2 w.1

/-- The contraction solution, with the first component the actual input velocity. -/
theorem native_hamiltonian_vector_iff
    (F : E × E → ℝ) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x : E, Function.Bijective (fun v : E => momentum F (x,v)))
    (hnd : ∀ z : E × E, ∃ B : E ≃L[ℝ] Covector E,
      fderiv ℝ (fun v : E => momentum F (z.1,v)) z.2 = B.toContinuousLinearMap)
    (z : E × E) (u : E × Covector E) :
    (∀ w : E × Covector E, canonicalPair u w =
      fderiv ℝ (hamiltonian F hb) (legendre F z) w) ↔
    u = (z.2, positionCovector F z) := by
  have h := (hamiltonian_hasFDerivAt F hf hb hnd (legendre F z)).fderiv
  have hInv : (legendreEquiv F hb).symm (legendre F z) = z :=
    (legendreEquiv F hb).symm_apply_apply z
  rw [h, hInv]
  constructor
  · intro hu
    have h1 : u.1 = z.2 := by
      by_contra hn
      obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr hn)
      let ψ : Covector E := φ.toContinuousLinearMap
      have htest := hu (0, ψ)
      rw [signedDifferential_apply] at htest
      have hψ : ψ u.1 = ψ z.2 := by simpa [canonicalPair] using htest
      apply hφ
      rw [map_sub]
      exact sub_eq_zero.mpr hψ
    have h2 : u.2 = positionCovector F z := by
      ext x
      have hx := hu (x, 0)
      rw [signedDifferential_apply] at hx
      simpa [canonicalPair] using hx
    exact Prod.ext h1 h2
  · intro hu w
    rw [hu, signedDifferential_apply]
    rfl

/-- On any supplied true configuration curve and its supplied actual velocity,
the native Legendre-lifted curve is an integral curve of the signed canonical
Hamilton field at t iff the literal Euler–Lagrange momentum equation holds. -/
theorem actual_curve_hamilton_iff_euler_lagrange
    (F : E × E → ℝ) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x : E, Function.Bijective (fun v : E => momentum F (x,v)))
    (hnd : ∀ z : E × E, ∃ B : E ≃L[ℝ] Covector E,
      fderiv ℝ (fun v : E => momentum F (z.1,v)) z.2 = B.toContinuousLinearMap)
    (q v : ℝ → E) (t : ℝ) (hq : HasDerivAt q (v t) t) :
    (∃ u : E × Covector E,
      HasDerivAt (fun s => legendre F (q s, v s)) u t ∧
      ∀ w : E × Covector E, canonicalPair u w =
        fderiv ℝ (hamiltonian F hb) (legendre F (q t, v t)) w) ↔
    HasDerivAt (fun s => momentum F (q s, v s)) (positionCovector F (q t, v t)) t := by
  constructor
  · rintro ⟨u,hu,hw⟩
    have he := (native_hamiltonian_vector_iff F hf hb hnd (q t,v t) u).mp hw
    subst u
    have hd := (ContinuousLinearMap.snd ℝ E (Covector E)).hasFDerivAt.comp_hasDerivAt t hu
    change HasDerivAt (fun s => (ContinuousLinearMap.snd ℝ E (Covector E))
      (legendre F (q s, v s))) ((ContinuousLinearMap.snd ℝ E (Covector E))
      (v t,positionCovector F (q t,v t))) t
    exact hd
  · intro hEL
    have hPair : HasDerivAt (fun s => (q s, momentum F (q s, v s)))
        (v t, positionCovector F (q t,v t)) t :=
      HasFDerivAtFilter.prodMk hq hEL
    refine ⟨(v t,positionCovector F (q t,v t)), hPair, ?_⟩
    exact (native_hamiltonian_vector_iff F hf hb hnd (q t,v t) _).mpr rfl

end FinitePhase

#print axioms position_eq_total_restriction
#print axioms inverse_coordinate_identities
#print axioms hamiltonian_hasFDerivAt
#print axioms hamiltonian_partials_at_legendre
#print axioms native_hamiltonian_vector_iff
#print axioms actual_curve_hamilton_iff_euler_lagrange

end CannasHarness.Chapter20ActualLegendreHamiltonEquation
