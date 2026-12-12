import CannasHarness.Chapter28ActualStockHaarSliceMetric
import CannasHarness.Chapter28ActualSymplecticMetricSkew
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualPositiveMetricRayleigh
open CannasHarness.Chapter28ActualStockHaarSliceMetric

section Semidefinite
variable {E:Type} [AddCommGroup E] [Module ℝ E]

/-- A zero of the diagonal of a true symmetric positive semidefinite
bilinear form is in its radical. This elementary real argument uses
an explicit tested vector, not a supplied eigenbasis or spectral root. -/
theorem actualSemidefinite_null_pair (C:BilinForm ℝ E)
    (hSym:∀x y:E,C x y=C y x) (hPos:∀x:E,0≤C x x)
    (v:E) (hv:C v v=0) (w:E) : C v w=0 := by
  let a := C w w
  let b := C v w
  have ha : 0≤a := hPos w
  have hd : 0<a+1 := by linarith
  let t := -b/(a+1)
  have he : C (v+t • w) (v+t • w)=2*t*b+t*t*a := by
    simp [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hv,hSym w v,a,b]
    ring
  have hp := hPos (v+t • w)
  rw [he] at hp
  have hbEq : 2*t*b+t*t*a = -((a+2)*(b*b))/((a+1)*(a+1)) := by
    dsimp only [t]
    field_simp [hd.ne']
    ring
  rw [hbEq] at hp
  by_contra hne
  have hbb : 0<b*b := mul_self_pos.mpr hne
  have hNeg : -((a+2)*(b*b))/((a+1)*(a+1))<0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by linarith) hbb)) (mul_pos hd hd)
  exact (not_lt_of_ge hp) hNeg

end Semidefinite

section Finite
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual positive metric Rayleigh ratio. The ambient norm is
not replaced by another norm on the carrier. -/
def actualPositiveRayleigh (g:BilinForm ℝ E) (T:E→ₗ[ℝ]E) (x:E) : ℝ :=
  g (T x) x/g x x

theorem actualPositiveRayleigh_continuousOn (g:BilinForm ℝ E) (T:E→ₗ[ℝ]E)
    (hg:∀x:E,x≠0→0<g x x) :
    ContinuousOn (actualPositiveRayleigh g T) {x:E|x≠0} := by
  have hG := actualFiniteRealBilinear_continuous g
  have hT : Continuous (fun v:E↦T v) := T.toContinuousLinearMap.continuous
  have h1 : Continuous (fun x:E↦g (T x) x) := hG.comp (hT.prodMk continuous_id)
  have h2 : Continuous (fun x:E↦g x x) := hG.comp (continuous_id.prodMk continuous_id)
  exact h1.continuousOn.div h2.continuousOn (fun x hx↦(hg x hx).ne')

omit [FiniteDimensional ℝ E] in
theorem actualPositiveRayleigh_scale (g:BilinForm ℝ E) (T:E→ₗ[ℝ]E)
    (hg:∀x:E,x≠0→0<g x x) (x:E) (hx:x≠0) (a:ℝ) (ha:a≠0) :
    actualPositiveRayleigh g T (a • x)=actualPositiveRayleigh g T x := by
  have h (u v:E) : g (a • u) (a • v)=(a*a)*g u v := by
    simp [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_assoc]
  unfold actualPositiveRayleigh
  rw [map_smul T,h,h]
  field_simp [ha,(hg x hx).ne']

omit [FiniteDimensional ℝ E] in
private theorem actualAmbientUnitNormalization (x:E) (hx:x≠0) :
    let u := (‖x‖⁻¹:ℝ) • x
    u∈Metric.sphere (0:E) 1 ∧ x=‖x‖ • u := by
  have hNorm : 0<‖x‖ := norm_pos_iff.mpr hx
  constructor
  · change dist ((‖x‖⁻¹:ℝ) • x) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hNorm.le),
      inv_mul_cancel₀ hNorm.ne']
  · rw [smul_smul,mul_inv_cancel₀ hNorm.ne',one_smul]

/-- A genuine nonzero eigenvector of the original real symmetric
operator for an arbitrary positive definite metric G. Proof:
maximize its Rayleigh quotient on the true compact ambient unit
sphere, use homogeneity, then use the actual radical of the
resulting nonnegative bilinear form. No spectral-theory import. -/
theorem exists_actualPositiveMetric_eigenvector (g:BilinForm ℝ E) (T:E→ₗ[ℝ]E)
    (hSym:∀x y:E,g x y=g y x) (hg:∀x:E,x≠0→0<g x x)
    (hT:∀x y:E,g (T x) y=g x (T y))
    {x₀:E} (hx₀:x₀≠0) :
    ∃(v:E)(r:ℝ),v≠0 ∧ T v=r • v := by
  let S := Metric.sphere (0:E) 1
  let F := actualPositiveRayleigh g T
  have hS : IsCompact S := isCompact_sphere _ _
  have hSn : S.Nonempty := ⟨‖x₀‖⁻¹ • x₀,(actualAmbientUnitNormalization x₀ hx₀).1⟩
  have hN (x:E) (hx:x∈S) : x≠0 := by
    intro r
    subst x
    change dist (0:E) 0=1 at hx
    simp at hx
  obtain ⟨v,hv,hMax⟩ := hS.exists_isMaxOn hSn
    ((actualPositiveRayleigh_continuousOn g T hg).mono hN)
  let r := F v
  have hGlob (x:E) (hx:x≠0) : F x≤r := by
    let u := ‖x‖⁻¹ • x
    obtain ⟨hu,hxU⟩ := actualAmbientUnitNormalization x hx
    have hq : F x=F u := calc
      F x=F (‖x‖ • u) := congrArg F hxU
      _=F u := actualPositiveRayleigh_scale g T hg u (hN u hu) ‖x‖ (norm_ne_zero_iff.mpr hx)
    rw [hq]
    exact hMax hu
  let C : BilinForm ℝ E := r • g - g.comp T LinearMap.id
  have hC (x y:E) : C x y=r*g x y-g (T x) y := rfl
  have hCs (x y:E) : C x y=C y x := by
    rw [hC,hC,hSym x y,hT x y,hSym x (T y)]
  have hCp (x:E) : 0≤C x x := by
    by_cases hx:x=0
    · simp [hx]
    · rw [hC,sub_nonneg]
      exact (div_le_iff₀ (hg x hx)).mp (hGlob x hx)
  have hCv : C v v=0 := by
    rw [hC,sub_eq_zero]
    exact div_mul_cancel₀ _ (hg v (hN v hv)).ne'
  have hZero (w:E) : g (T v-r • v) w=0 := by
    have hz := actualSemidefinite_null_pair C hCs hCp v hCv w
    rw [hC,sub_eq_zero] at hz
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,←hz,sub_self]
  refine ⟨v,r,hN v hv,sub_eq_zero.mp ?_⟩
  by_contra hh
  exact (ne_of_gt (hg _ hh)) (hZero _)

end Finite

#print axioms actualSemidefinite_null_pair
#print axioms exists_actualPositiveMetric_eigenvector
end CannasHarness.Chapter28ActualPositiveMetricRayleigh
