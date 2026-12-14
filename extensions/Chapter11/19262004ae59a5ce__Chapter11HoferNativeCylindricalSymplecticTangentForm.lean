import CannasHarness.Chapter11HoferNativeTwoComplexLinesSymplecticOrthogonalization
import CannasHarness.Chapter11HoferNativeCylindricalAlmostComplex

/-! The actual signed symplectization tangent form is
exp(height) times the height/contact pairing plus the genuine
contact exterior derivative. Compatibility follows from the
original symmetric positive horizontal pairing, not another J. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 900000
noncomputable section
open Function Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeBoundary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "V" => (ℝ×E)

def nativeHoferCylindricalSkewBilin (a : E→L[ℝ]ℝ) (D : LinearMap.BilinForm ℝ E) :
    LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂' ℝ ℝ (fun v w=>v.1*a w.2-w.1*a v.2+D v.2 w.2)
    (fun x y z=>by simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]; ring)
    (fun c x z=>by
      change (c*x.1)*a z.2-z.1*a (c • x.2)+D (c • x.2) z.2 =
        c*(x.1*a z.2-z.1*a x.2+D x.2 z.2)
      rw [map_smul,D.smul_left,smul_eq_mul]
      ring)
    (fun x y z=>by simp only [Prod.fst_add,Prod.snd_add,map_add,D.add_right]; ring)
    (fun c x z=>by
      change x.1*a (c • z.2)-(c*z.1)*a x.2+D x.2 (c • z.2) =
        c*(x.1*a z.2-z.1*a x.2+D x.2 z.2)
      rw [map_smul,D.smul_right,smul_eq_mul]
      ring)

theorem native_hofer_cylindrical_skew_bilin_apply
    (a : E→L[ℝ]ℝ) (D : LinearMap.BilinForm ℝ E) (v w : V) :
    nativeHoferCylindricalSkewBilin a D v w=v.1*a w.2-w.1*a v.2+D v.2 w.2 := rfl

private theorem cylindrical_projection_in_kernel (a : E→L[ℝ]ℝ) (R : E) (hR : a R=1) (v : E) :
    a (v-a v • R)=0 := by simp [map_sub,map_smul,smul_eq_mul,hR]

private theorem cylindrical_projection_does_not_change_exterior
    (a : E→L[ℝ]ℝ) (D : LinearMap.BilinForm ℝ E) (R : E)
    (hAlt : ∀ v,D v v=0) (hReeb : ∀ v,D R v=0) (v w : E) :
    D (v-a v • R) (w-a w • R)=D v w := by
  have hRight (u : E) : D u R=0 := by
    rw [native_hofer_actual_alternating_pair_skew D hAlt R u,hReeb,neg_zero]
  simp [D.sub_right,D.smul_right,hReeb,hRight]

theorem native_hofer_cylindrical_skew_bilin_alternating
    (a : E→L[ℝ]ℝ) (D : LinearMap.BilinForm ℝ E) (hAlt : ∀ v,D v v=0) (v : V) :
    nativeHoferCylindricalSkewBilin a D v v=0 := by
  rw [native_hofer_cylindrical_skew_bilin_apply,hAlt,sub_self,add_zero]

theorem native_hofer_cylindrical_skew_bilin_invariant
    (a : E→L[ℝ]ℝ) (D : LinearMap.BilinForm ℝ E) (R : E) (J : E→L[ℝ]E)
    (hR : a R=1) (hAlt : ∀ v,D v v=0) (hReeb : ∀ v,D R v=0)
    (hJ : ∀ v,a v=0→a (J v)=0)
    (hInv : ∀ v w,a v=0→a w=0→D (J v) (J w)=D v w) (v w : V) :
    nativeHoferCylindricalSkewBilin a D (nativeCylindricalJ a R J v) (nativeCylindricalJ a R J w)=
      nativeHoferCylindricalSkewBilin a D v w := by
  let ξ := v.2-a v.2 • R
  let η := w.2-a w.2 • R
  have hξ : a ξ=0 := cylindrical_projection_in_kernel a R hR v.2
  have hη : a η=0 := cylindrical_projection_in_kernel a R hR w.2
  have hX : a (v.1 • R+J ξ)=v.1 := by
    simp [map_add,map_smul,smul_eq_mul,hR,hJ ξ hξ]
  have hY : a (w.1 • R+J η)=w.1 := by
    simp [map_add,map_smul,smul_eq_mul,hR,hJ η hη]
  have hRight (u : E) : D u R=0 := by
    rw [native_hofer_actual_alternating_pair_skew D hAlt R u,hReeb,neg_zero]
  have hD : D (v.1 • R+J ξ) (w.1 • R+J η)=D v.2 w.2 := by
    calc
      _=D (J ξ) (J η) := by
        simp [D.add_right,D.smul_right,hReeb,hRight]
      _=D ξ η := hInv ξ η hξ hη
      _=_ := cylindrical_projection_does_not_change_exterior a D R hAlt hReeb v.2 w.2
  rw [native_hofer_cylindrical_skew_bilin_apply,native_cylindrical_J_apply,native_cylindrical_J_apply,
    native_hofer_cylindrical_skew_bilin_apply]
  change (-a v.2)*a (w.1 • R+J η)-(-a w.2)*a (v.1 • R+J ξ)+D (v.1 • R+J ξ) (w.1 • R+J η)=_
  rw [hX,hY,hD]
  ring

theorem native_hofer_cylindrical_skew_bilin_positive
    (a : E→L[ℝ]ℝ) (D : LinearMap.BilinForm ℝ E) (R : E) (J : E→L[ℝ]E)
    (hR : a R=1) (hAlt : ∀ v,D v v=0) (hReeb : ∀ v,D R v=0)
    (hJ : ∀ v,a v=0→a (J v)=0)
    (hPositive : ∀ v,a v=0→v≠0→0<D v (J v)) (v : V) (hv : v≠0) :
    0<nativeHoferCylindricalSkewBilin a D v (nativeCylindricalJ a R J v) := by
  let ξ := v.2-a v.2 • R
  have hξ : a ξ=0 := cylindrical_projection_in_kernel a R hR v.2
  have hX : a (v.1 • R+J ξ)=v.1 := by
    simp [map_add,map_smul,smul_eq_mul,hR,hJ ξ hξ]
  have hRight (u : E) : D u R=0 := by
    rw [native_hofer_actual_alternating_pair_skew D hAlt R u,hReeb,neg_zero]
  have hD : D v.2 (v.1 • R+J ξ)=D ξ (J ξ) := by
    rw [D.add_right,D.smul_right,hRight,mul_zero,zero_add]
    change D v.2 (J ξ)=D (v.2-a v.2 • R) (J ξ)
    rw [D.sub_left,D.smul_left,hReeb,mul_zero,sub_zero]
  have hSq : nativeHoferCylindricalSkewBilin a D v (nativeCylindricalJ a R J v) =
      v.1^2+(a v.2)^2+D ξ (J ξ) := by
    rw [native_hofer_cylindrical_skew_bilin_apply,native_cylindrical_J_apply]
    change v.1*a (v.1 • R+J ξ)-(-a v.2)*a v.2+D v.2 (v.1 • R+J ξ)=_
    rw [hX,hD]
    ring
  rw [hSq]
  by_cases hz : ξ=0
  · rw [hz,D.zero_left,add_zero]
    have hNon : v.1≠0∨a v.2≠0 := by
      by_contra! hh
      apply hv
      have hv2 : v.2=0 := by
        change v.2-a v.2 • R=0 at hz
        simpa [hh.2] using hz
      exact Prod.ext hh.1 hv2
    rcases hNon with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hPositive ξ hξ hz)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [NormedSpace ℝ E] in
private theorem update_eval_first (v w : E) : update ![(0:E),w] (0:Fin 2) v= ![v,w] := by
  funext i
  fin_cases i <;> simp [Function.update]

omit [NormedSpace ℝ E] in
private theorem update_eval_second (v w : E) : update ![v,(0:E)] (1:Fin 2) w= ![v,w] := by
  funext i
  fin_cases i <;> simp [Function.update]

def nativeHoferActualContactExteriorBilin (α : Form E M 1) (p : M) : LinearMap.BilinForm ℝ E :=
  let B : E [⋀^Fin 2]→ₗ[ℝ]ℝ := (Form.exteriorDerivative α p).toAlternatingMap
  LinearMap.mk₂' ℝ ℝ (fun u v=>B ![u,v])
    (fun x y z=>by simpa only [update_eval_first] using B.map_update_add ![0,z] 0 x y)
    (fun c x z=>by simpa only [update_eval_first] using B.map_update_smul ![0,z] 0 c x)
    (fun x y z=>by simpa only [update_eval_second] using B.map_update_add ![x,0] 1 y z)
    (fun c x z=>by simpa only [update_eval_second] using B.map_update_smul ![x,0] 1 c z)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_hofer_actual_contact_exterior_bilin_apply (α : Form E M 1) (p : M) (v w : E) :
    nativeHoferActualContactExteriorBilin α p v w=Form.eval₂ (Form.exteriorDerivative α) p v w := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_hofer_actual_contact_exterior_bilin_alternating (α : Form E M 1) (p : M) (v : E) :
    nativeHoferActualContactExteriorBilin α p v v=0 := by
  let B : E [⋀^Fin 2]→ₗ[ℝ]ℝ := (Form.exteriorDerivative α p).toAlternatingMap
  change B ![v,v]=0
  exact B.map_eq_zero_of_eq ![v,v] (i:=0) (j:=1) rfl (by decide)

def nativeHoferActualSymplectizationTangentPairing (α : Form E M 1) (b : ℝ) (p : M) :
    LinearMap.BilinForm ℝ V :=
  Real.exp b • nativeHoferCylindricalSkewBilin (nativeHoferContactCovector α p)
    (nativeHoferActualContactExteriorBilin α p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_hofer_actual_symplectization_tangent_pairing_apply
    (α : Form E M 1) (b : ℝ) (p : M) (v w : V) :
    nativeHoferActualSymplectizationTangentPairing α b p v w =
      Real.exp b * (v.1*Form.eval₁ α p w.2 - w.1*Form.eval₁ α p v.2 +
        Form.eval₂ (Form.exteriorDerivative α) p v.2 w.2) := by
  change Real.exp b * nativeHoferCylindricalSkewBilin (nativeHoferContactCovector α p)
    (nativeHoferActualContactExteriorBilin α p) v w=_
  rw [native_hofer_cylindrical_skew_bilin_apply,native_hofer_contact_covector_apply,
    native_hofer_contact_covector_apply,native_hofer_actual_contact_exterior_bilin_apply]

theorem native_hofer_actual_symplectization_tangent_pairing_compatible
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (b : ℝ) (p : M) (hR : IsReebVectorField α R)
    (hJ : ∀ v,Form.eval₁ α p v=0→Form.eval₁ α p (J p v)=0)
    (hJ₂ : ∀ v,Form.eval₁ α p v=0→J p (J p v)= -v)
    (hSym : ∀ v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPositive : ∀ v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v)) :
    let B := nativeHoferActualSymplectizationTangentPairing α b p
    let I := nativeCylindricalJAt α R J p
    (∀ v,B v v=0) ∧ (∀ v w,B (I v) (I w)=B v w) ∧
      ∀ v,v≠0→0<B v (I v) := by
  let D := nativeHoferActualContactExteriorBilin α p
  let a := nativeHoferContactCovector α p
  let X : E := R.atPoint p
  have hX : a X=1 := (native_hofer_contact_covector_apply α p X).trans (hR p).1
  have hDR (v : E) : D X v=0 := (native_hofer_actual_contact_exterior_bilin_apply α p X v).trans ((hR p).2 v)
  have hAlt (v : E) : D v v=0 := native_hofer_actual_contact_exterior_bilin_alternating α p v
  have hJ0 (v : E) (hv : a v=0) : a (J p v)=0 :=
    (native_hofer_contact_covector_apply α p (J p v)).trans
      (hJ v ((native_hofer_contact_covector_apply α p v).symm.trans hv))
  have hInv (v w : E) (hv : a v=0) (hw : a w=0) : D (J p v) (J p w)=D v w := by
    have hv₀ := (native_hofer_contact_covector_apply α p v).symm.trans hv
    have hw₀ := (native_hofer_contact_covector_apply α p w).symm.trans hw
    have h : D (J p v) (J p w)=D w (J p (J p v)) :=
      hSym (J p v) w (hJ v hv₀) hw₀
    rw [hJ₂ v hv₀,D.neg_right,native_hofer_actual_alternating_pair_skew D hAlt v w,neg_neg] at h
    exact h
  have hPos (v : E) (h : a v=0) (hn : v≠0) : 0<D v (J p v) :=
    hPositive v ((native_hofer_contact_covector_apply α p v).symm.trans h) hn
  refine ⟨?_,?_,?_⟩
  · intro v
    change Real.exp b * nativeHoferCylindricalSkewBilin a D v v=0
    rw [native_hofer_cylindrical_skew_bilin_alternating a D hAlt v,mul_zero]
  · intro v w
    let I := nativeCylindricalJ a X (J p)
    change Real.exp b * nativeHoferCylindricalSkewBilin a D (I v) (I w)=
      Real.exp b * nativeHoferCylindricalSkewBilin a D v w
    exact congrArg (fun t : ℝ=>Real.exp b*t)
      (native_hofer_cylindrical_skew_bilin_invariant a D X (J p) hX hAlt hDR hJ0 hInv v w)
  · intro v hv
    change 0<Real.exp b * nativeHoferCylindricalSkewBilin a D v (nativeCylindricalJ a X (J p) v)
    exact mul_pos (Real.exp_pos b)
      (native_hofer_cylindrical_skew_bilin_positive a D X (J p) hX hAlt hDR hJ0 hPos v hv)

#print axioms native_hofer_cylindrical_skew_bilin_invariant
#print axioms native_hofer_cylindrical_skew_bilin_positive
#print axioms native_hofer_actual_contact_exterior_bilin_apply
#print axioms native_hofer_actual_contact_exterior_bilin_alternating
#print axioms native_hofer_actual_symplectization_tangent_pairing_apply
#print axioms native_hofer_actual_symplectization_tangent_pairing_compatible
end CannasHarness.Smooth.Ch11HoferNativeIntersection
