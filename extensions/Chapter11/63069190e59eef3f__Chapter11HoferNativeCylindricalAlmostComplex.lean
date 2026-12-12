import CannasHarness.Chapter11HoferNativeCayleyCharacteristicBudget

/-! The genuine cylindrical almost complex operator on the product
tangent fiber and the equivalence with the native Hofer CR system. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 480000
noncomputable section
open Function Manifold Set
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual linear cylindrical lift: it sends ∂s to the Reeb
direction, the Reeb direction to -∂s, and restricts to J on ker a. -/
def nativeCylindricalJ (a : E→L[ℝ]ℝ) (r : E) (J : E→L[ℝ]E) :
    (ℝ×E)→L[ℝ](ℝ×E) :=
  ((-a).comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
    (((ContinuousLinearMap.toSpanSingleton ℝ r).comp (ContinuousLinearMap.fst ℝ ℝ E)) +
      (J.comp (ContinuousLinearMap.id ℝ E - a.smulRight r)).comp (ContinuousLinearMap.snd ℝ ℝ E))

theorem native_cylindrical_J_apply (a : E→L[ℝ]ℝ) (r : E) (J : E→L[ℝ]E) (s : ℝ) (v : E) :
    nativeCylindricalJ a r J (s,v)=(-a v,s • r+J (v-a v • r)) := rfl

theorem native_cylindrical_J_square (a : E→L[ℝ]ℝ) (r : E) (J : E→L[ℝ]E)
    (hR : a r=1) (hJ : ∀ w,a w=0→a (J w)=0) (hJ₂ : ∀ w,a w=0→J (J w)=-w)
    (w : ℝ×E) : nativeCylindricalJ a r J (nativeCylindricalJ a r J w)=-w := by
  rcases w with ⟨s,v⟩
  let h := v-a v • r
  have ha : a h=0 := by simp [h,map_sub,map_smul,hR,smul_eq_mul]
  have has : a (s • r + J h)=s := by simp [map_add,map_smul,hR,hJ h ha,smul_eq_mul]
  rw [native_cylindrical_J_apply,native_cylindrical_J_apply]
  change (-a (s • r+J h),(-a v) • r+J (s • r+J h-a (s • r+J h) • r))=(-(s,v))
  rw [has]
  have hcancel : s • r+J h-s • r=J h := by abel
  rw [hcancel,hJ₂ h ha]
  apply Prod.ext
  · rfl
  · change (-a v) • r+(-h)=-v
    dsimp only [h]
    rw [neg_smul]
    abel

theorem native_cylindrical_J_injective (a : E→L[ℝ]ℝ) (r : E) (J : E→L[ℝ]E)
    (hR : a r=1) (hJ : ∀ w,a w=0→a (J w)=0) (hJ₂ : ∀ w,a w=0→J (J w)=-w) :
    Injective (nativeCylindricalJ a r J) := by
  intro v w h
  apply neg_injective
  simpa only [native_cylindrical_J_square a r J hR hJ hJ₂] using congrArg (nativeCylindricalJ a r J) h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold IE ∞ M] in
def nativeHoferContactCovector (α : Form E M 1) (p : M) : E→L[ℝ]ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (α p)

omit [IsManifold IE ∞ M] in
theorem native_hofer_contact_covector_apply (α : Form E M 1) (p : M) (v : E) :
    nativeHoferContactCovector α p v=Form.eval₁ α p v := by
  change (α p) (fun _=>v)=(α p) ![v]
  congr 1
  funext i
  fin_cases i
  rfl

def nativeCylindricalJAt (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (p : M) : (ℝ×E)→L[ℝ](ℝ×E) :=
  nativeCylindricalJ (nativeHoferContactCovector α p) (show E from R.atPoint p) (J p)

theorem native_cylindrical_J_at_apply (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (p : M) (s : ℝ) (v : E) :
    nativeCylindricalJAt α R J p (s,v)=
      (-Form.eval₁ α p v,s • (show E from R.atPoint p)+J p (reebProjection α R p v)) := by
  rw [nativeCylindricalJAt,native_cylindrical_J_apply,native_hofer_contact_covector_apply,
      reebProjection_apply]

theorem native_cylindrical_J_at_square (α : Form E M 1) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w) (p : M) (w : ℝ×E) :
    nativeCylindricalJAt α R J p (nativeCylindricalJAt α R J p w)=-w := by
  apply native_cylindrical_J_square
  · rw [native_hofer_contact_covector_apply]
    exact (hR p).1
  · intro v
    simpa only [native_hofer_contact_covector_apply] using hJ p v
  · intro v
    simpa only [native_hofer_contact_covector_apply] using hJ₂ p v

omit [IsManifold IE ∞ M] in
theorem native_symplectization_product_actual_derivative
    (u : P→M) (a : P→ℝ) (z w : P) (hu : MDifferentiableAt IP IE u z) (ha : DifferentiableAt ℝ a z) :
    mfderiv IP (ModelWithCorners.prod IR IE) (fun x=>(a x,u x)) z w=
      (fderiv ℝ a z w,mfderiv IP IE u z w) :=
  congrArg (fun L : P→L[ℝ](ℝ×E)=>L w)
    ((ha.hasFDerivAt.hasMFDerivAt.prodMk hu.hasMFDerivAt).mfderiv)

theorem actual_native_symplectization_CR_iff_product_equation
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (u : P→M) (a : P→ℝ) (z : P) (hu : MDifferentiableAt IP IE u z) (ha : DifferentiableAt ℝ a z) :
    let D := mfderiv IP (ModelWithCorners.prod IR IE) (fun x=>(a x,u x)) z
    CylindricalCRAt α R (J (u z)) u a z ↔ D domainT=nativeCylindricalJAt α R J (u z) (D domainS) := by
  change CylindricalCRAt α R (J (u z)) u a z ↔
    mfderiv IP (ModelWithCorners.prod IR IE) (fun x=>(a x,u x)) z domainT =
      nativeCylindricalJAt α R J (u z) (mfderiv IP (ModelWithCorners.prod IR IE) (fun x=>(a x,u x)) z domainS)
  rw [native_symplectization_product_actual_derivative u a z domainT hu ha,
      native_symplectization_product_actual_derivative u a z domainS hu ha,
      native_cylindrical_J_at_apply]
  let aS := fderiv ℝ a z domainS
  let aT := fderiv ℝ a z domainT
  let vS : E := mfderiv IP IE u z domainS
  let vT : E := mfderiv IP IE u z domainT
  let p := u z
  let r : E := R.atPoint p
  let A := nativeHoferContactCovector α p
  let π := reebProjection α R p
  let vJ := J p (π vS)
  change CylindricalCRAt α R (J (u z)) u a z ↔ (aT,vT)=(-Form.eval₁ α p vS,aS • r+vJ)
  have hdec : vT=Form.eval₁ α p vT • r+π vT := by
    rw [show π vT=reebProjection α R p vT from rfl,reebProjection_apply]
    abel
  constructor
  · intro hc
    exact Prod.ext hc.real_t (hdec.trans (congrArg₂ (fun (t : ℝ) (v : E)=>t • r+v)
      hc.real_s.symm hc.horizontal_t))
  · intro hc
    have hT : aT= -Form.eval₁ α p vS := congrArg Prod.fst hc
    have hV : vT=aS • r+vJ := congrArg Prod.snd hc
    have hJ0 : Form.eval₁ α p vJ=0 :=
      hJ p (π vS) (reebProjection_in_contact_plane α R hR p vS)
    have hAr : A r=1 := (native_hofer_contact_covector_apply α p r).trans (hR p).1
    have haVJ : A vJ=0 := (native_hofer_contact_covector_apply α p vJ).trans hJ0
    have hS : aS=Form.eval₁ α p vT := by
      rw [←native_hofer_contact_covector_apply α p vT]
      change aS=A vT
      rw [hV,map_add,map_smul,hAr,haVJ,smul_eq_mul,mul_one,add_zero]
    have hH : π vT=vJ := by
      rw [show π vT=reebProjection α R p vT from rfl,reebProjection_apply,←hS,hV]
      abel
    exact ⟨hS,hT,hH⟩

#print axioms native_cylindrical_J_square
#print axioms native_cylindrical_J_injective
#print axioms native_cylindrical_J_at_square
#print axioms actual_native_symplectization_CR_iff_product_equation
end CannasHarness.Smooth.Ch11HoferNativeBoundary
