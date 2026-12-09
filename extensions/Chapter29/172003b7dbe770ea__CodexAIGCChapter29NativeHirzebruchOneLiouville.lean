import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneMoment
import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneChartBasis
import CannasHarness.CodexAIGCChapter29NativeHirzebruchAmbientForm

/-! Exact algebraic and differential Liouville comparison for
Homework 22.3. The one-form is the book's ambient half-normalized
sphere form in the actual complex coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open Set Topology
open scoped Manifold ContDiff InnerProductSpace BigOperators
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

theorem hirzComplexPairing_product (a b A B : ℂ) :
    hirzComplexPairing (a*b) (A*b+a*B) =
      Complex.normSq b*hirzComplexPairing a A + Complex.normSq a*hirzComplexPairing b B := by
  simp only [hirzComplexPairing,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.normSq_apply]
  ring

theorem hirzComplexPairing_realRadial (z Z : ℂ) (r R : ℝ) :
    hirzComplexPairing ((r:ℂ)*z) ((R:ℂ)*z+(r:ℂ)*Z) =
      r^2*hirzComplexPairing z Z := by
  simp only [hirzComplexPairing,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

def hirzLiouvilleComplex (n : ℕ) : Form (HopfCoords n) (HopfCoords n) 1 :=
  Form.pullback (E := HopfCoords n) (realifyHopfCoordsCLM n) (reebSphereAmbientForm n)

theorem hirzLiouvilleComplex_eval (n : ℕ) (x y : HopfCoords n) :
    Form.eval₁ (hirzLiouvilleComplex n) x y =
      (1/2:ℝ) * ∑ i, hirzComplexPairing (x i) (y i) := by
  let L := realifyHopfCoordsCLM n
  have hL : mfderiv 𝓘(ℝ,HopfCoords n) 𝓘(ℝ,ReebSphereAmbient n) L x = L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  change (reebSphereAmbientForm n (L x)) (fun _ ↦
      mfderiv 𝓘(ℝ,HopfCoords n) 𝓘(ℝ,ReebSphereAmbient n) L x y) = _
  rw [hL]
  change Form.eval₁ (reebSphereAmbientForm n) (L x) (L y) = _
  rw [sigma_eval,inner_quarterTurn]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (L x) (sphereXIndex n i) * (L y) (sphereYIndex n i) -
    (L x) (sphereYIndex n i) * (L y) (sphereXIndex n i) = _
  change hirzComplexPairing (complexCoordinates n (L x) i) (complexCoordinates n (L y) i) = _
  rw [realifyHopfCoordsCLM_apply,realifyHopfCoordsCLM_apply,
    complexCoordinates_realify,complexCoordinates_realify]

section FlatDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hirzLiouvilleComplex_pullback_eval (n : ℕ) (f : E → HopfCoords n) (x y : E) :
    Form.eval₁ (Form.pullback (E := E) f (hirzLiouvilleComplex n)) x y =
      (1/2:ℝ) * ∑ i, hirzComplexPairing (f x i) ((fderiv ℝ f x) y i) := by
  change (hirzLiouvilleComplex n (f x)) (fun _ ↦
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,HopfCoords n) f x y) = _
  rw [mfderiv_eq_fderiv]
  exact hirzLiouvilleComplex_eval n _ _

private theorem hirzFlat_coordDiff (n : ℕ) (f : E → HopfCoords n) (x : E)
    (hf : DifferentiableAt ℝ f x) (j : Fin (n+1)) :
    HasFDerivAt (fun u ↦ f u j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℂ) j).comp
        (fderiv ℝ f x)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℂ) j).hasFDerivAt.comp x
    hf.hasFDerivAt

private theorem hirzFlat_coordDiff_apply (n : ℕ) (f : E → HopfCoords n) (x y : E)
    (hf : DifferentiableAt ℝ f x) (j : Fin (n+1)) :
    fderiv ℝ (fun u ↦ f u j) x y = fderiv ℝ f x y j := by
  rw [(hirzFlat_coordDiff n f x hf j).fderiv]
  rfl

theorem hirzOneTripleFamily_contDiff (u v : E → HopfCoords 1)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ hirzBlowupTriple (v x) (u x)) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (contDiff_pi.mp hu 1).mul (contDiff_pi.mp hv 0)
  · exact (contDiff_pi.mp hu 1).mul (contDiff_pi.mp hv 1)
  · exact contDiff_pi.mp hu 0

theorem hirzOneRadialFamily_contDiff (r : E → ℝ) (v : E → HopfCoords 1)
    (hr : ContDiff ℝ ∞ r) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ hirzRadial (r x) (v x)) := by
  apply contDiff_pi.mpr
  intro j
  have hR : ContDiff ℝ ∞ (fun x ↦ (r x : ℂ)) := Complex.ofRealCLM.contDiff.comp hr
  exact hR.mul (contDiff_pi.mp hv j)

theorem hirzOneTripleFamily_fderiv (u v : E → HopfCoords 1)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x y : E) :
    fderiv ℝ (fun t ↦ hirzBlowupTriple (v t) (u t)) x y =
      ![(fderiv ℝ u x y 1)*v x 0 + u x 1*(fderiv ℝ v x y 0),
        (fderiv ℝ u x y 1)*v x 1 + u x 1*(fderiv ℝ v x y 1),fderiv ℝ u x y 0] := by
  let f : E → HopfCoords 2 := fun t ↦ hirzBlowupTriple (v t) (u t)
  have hf := (hirzOneTripleFamily_contDiff u v hu hv).differentiable (by simp) x
  have hU := hu.differentiable (by simp) x
  have hV := hv.differentiable (by simp) x
  funext j
  have H (i : Fin 2) :
      fderiv ℝ (fun t ↦ u t 1*v t i) x y =
        (fderiv ℝ u x y 1)*v x i + u x 1*(fderiv ℝ v x y i) := by
    change fderiv ℝ ((fun t ↦ u t 1)*(fun t ↦ v t i)) x y = _
    rw [((hirzFlat_coordDiff 1 u x hU 1).mul (hirzFlat_coordDiff 1 v x hV i)).fderiv]
    change u x 1*(fderiv ℝ v x y i) + v x i*(fderiv ℝ u x y 1) = _
    ring
  rw [← hirzFlat_coordDiff_apply 2 f x y hf j]
  fin_cases j
  · exact H 0
  · exact H 1
  · exact hirzFlat_coordDiff_apply 1 u x y hU 0

theorem hirzOneRadialFamily_fderiv (r : E → ℝ) (v : E → HopfCoords 1)
    (hr : ContDiff ℝ ∞ r) (hv : ContDiff ℝ ∞ v) (x y : E) (i : Fin 2) :
    fderiv ℝ (fun t ↦ hirzRadial (r t) (v t)) x y i =
      (fderiv ℝ r x y : ℂ)*v x i + (r x : ℂ)*(fderiv ℝ v x y i) := by
  let f : E → HopfCoords 1 := fun t ↦ hirzRadial (r t) (v t)
  have hf := (hirzOneRadialFamily_contDiff r v hr hv).differentiable (by simp) x
  have hR := (Complex.ofRealCLM.hasFDerivAt).comp x
    ((hr.differentiable (by simp) x).hasFDerivAt)
  have hV := hv.differentiable (by simp) x
  rw [← hirzFlat_coordDiff_apply 1 f x y hf i]
  change fderiv ℝ ((Complex.ofRealCLM ∘ r)*(fun t ↦ v t i)) x y = _
  rw [(hR.mul (hirzFlat_coordDiff 1 v x hV i)).fderiv]
  change (r x : ℂ)*(fderiv ℝ v x y i) + v x i*(fderiv ℝ r x y : ℂ) = _
  ring

/-- Actual half-normalized Liouville pullback equality, for arbitrary
smooth lifts into the two unit sphere factors. The analytic family
is in raw homogeneous coordinates, not a stipulated quotient form. -/
theorem hirzOneLiouville_lifts
    (u v : E → HopfCoords 1) (r : E → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hr : ContDiff ℝ ∞ r)
    (hU : ∀ x, Complex.normSq (u x 0) + Complex.normSq (u x 1) = 1)
    (hV : ∀ x, Complex.normSq (v x 0) + Complex.normSq (v x 1) = 1)
    (hR : ∀ x, (r x)^2 = 2 - Complex.normSq (u x 0)) :
    Form.pullback (E := E) (fun t ↦ hirzBlowupTriple (v t) (u t)) (hirzLiouvilleComplex 2) +
      Form.pullback (E := E) v (hirzLiouvilleComplex 1) =
      Form.pullback (E := E) u (hirzLiouvilleComplex 1) +
      Form.pullback (E := E) (fun t ↦ hirzRadial (r t) (v t)) (hirzLiouvilleComplex 1) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : (fun _ : Fin 1 ↦ w 0) = w := funext fun i ↦ by rw [Fin.eq_zero i]
  conv => lhs; rw [← hw]
  conv => rhs; rw [← hw]
  let y : E := w 0
  change
    Form.eval₁ (Form.pullback (E := E) (fun t ↦ hirzBlowupTriple (v t) (u t))
        (hirzLiouvilleComplex 2)) x y +
      Form.eval₁ (Form.pullback (E := E) v (hirzLiouvilleComplex 1)) x y =
      Form.eval₁ (Form.pullback (E := E) u (hirzLiouvilleComplex 1)) x y +
      Form.eval₁ (Form.pullback (E := E) (fun t ↦ hirzRadial (r t) (v t))
        (hirzLiouvilleComplex 1)) x y
  simp only [hirzLiouvilleComplex_pullback_eval]
  change (1/2:ℝ)*(∑ i : Fin 3, hirzComplexPairing (hirzBlowupTriple (v x) (u x) i)
      (fderiv ℝ (fun t ↦ hirzBlowupTriple (v t) (u t)) x y i)) +
    (1/2:ℝ)*(∑ i : Fin 2, hirzComplexPairing (v x i) (fderiv ℝ v x y i)) =
    (1/2:ℝ)*(∑ i : Fin 2, hirzComplexPairing (u x i) (fderiv ℝ u x y i)) +
    (1/2:ℝ)*(∑ i : Fin 2, hirzComplexPairing (hirzRadial (r x) (v x) i)
      (fderiv ℝ (fun t ↦ hirzRadial (r t) (v t)) x y i))
  simp only [Fin.sum_univ_two,Fin.sum_univ_three]
  rw [hirzOneTripleFamily_fderiv u v hu hv x y,
    hirzOneRadialFamily_fderiv r v hr hv x y 0,hirzOneRadialFamily_fderiv r v hr hv x y 1]
  let a := u x 0
  let b := u x 1
  let c := v x 0
  let d := v x 1
  let A := fderiv ℝ u x y 0
  let B := fderiv ℝ u x y 1
  let C := fderiv ℝ v x y 0
  let D := fderiv ℝ v x y 1
  let p := r x
  let P := fderiv ℝ r x y
  change (1/2:ℝ)*(hirzComplexPairing (b*c) (B*c+b*C) +
      hirzComplexPairing (b*d) (B*d+b*D) + hirzComplexPairing a A) +
      (1/2:ℝ)*(hirzComplexPairing c C + hirzComplexPairing d D) =
      (1/2:ℝ)*(hirzComplexPairing a A + hirzComplexPairing b B) +
      (1/2:ℝ)*(hirzComplexPairing ((p:ℂ)*c) ((P:ℂ)*c+(p:ℂ)*C) +
        hirzComplexPairing ((p:ℂ)*d) ((P:ℂ)*d+(p:ℂ)*D))
  rw [hirzComplexPairing_realRadial c C p P,hirzComplexPairing_realRadial d D p P]
  simp only [hirzComplexPairing_product]
  have eU : Complex.normSq a + Complex.normSq b = 1 := hU x
  have eV : Complex.normSq c + Complex.normSq d = 1 := hV x
  have eR : p^2 = 2-Complex.normSq a := hR x
  linear_combination (1/2:ℝ)*hirzComplexPairing b B * eV +
    (1/2:ℝ)*(hirzComplexPairing c C + hirzComplexPairing d D) * eU -
    (1/2:ℝ)*(hirzComplexPairing c C + hirzComplexPairing d D) * eR

end FlatDomain

end CannasHarness.Delzant.Ch29Hirzebruch
