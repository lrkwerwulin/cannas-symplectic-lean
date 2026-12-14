import CannasHarness.Chapter18PuncturedPlaneFiberTopology
import CannasHarness.Chapter18ActualOpenHamiltonianRestriction
import CannasHarness.Chapter18ActualCompactBandFullEndpointTensor

/-! The punctured plane with the genuine rescaled symplectic form
((1+x²+y²)/(x²+y²)) dy∧dx and original Hamiltonian x. Its actual
Hamiltonian field is the restriction of a smooth bounded ambient
vertical field which vanishes only at the excluded point. Every
point of every joint value is regular. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PuncturedPlane

open Ch18JointRegular Ch06ActualTimeFlow
local notation "IP" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,Fin 1→ℝ)

def radialSq (p : Plane) : ℝ := p.1^2+p.2^2

theorem radialSq_nonneg (p : Plane) : 0≤radialSq p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radialSq_pos {p : Plane} (hp : p≠0) : 0<radialSq p := by
  by_contra! h
  have h' : p.1^2+p.2^2≤0 := h
  have hx : p.1^2=0 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  have hy : p.2^2=0 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  exact hp (Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy))

theorem radialSq_smooth : ContDiff ℝ ∞ radialSq :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.pow 2).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.pow 2)

def ambientVerticalSpeed (p : Plane) : ℝ := radialSq p/(1+radialSq p)
def ambientVerticalField (p : Plane) : Plane := (0,ambientVerticalSpeed p)

theorem ambientVerticalField_smooth : ContDiff ℝ ∞ ambientVerticalField := by
  have hD : ContDiff ℝ ∞ (fun p : Plane=>1+radialSq p) := contDiff_const.add radialSq_smooth
  have hpos (p : Plane) : 0<1+radialSq p := by linarith [radialSq_nonneg p]
  exact contDiff_const.prodMk (radialSq_smooth.div hD (fun p=>ne_of_gt (hpos p)))

theorem ambientVerticalField_bound (p : Plane) : ‖ambientVerticalField p‖≤1 := by
  have hpos : 0<1+radialSq p := by linarith [radialSq_nonneg p]
  have hV : 0≤ambientVerticalSpeed p := div_nonneg (radialSq_nonneg p) hpos.le
  have h₁ : ambientVerticalSpeed p≤1 := (div_le_one hpos).mpr (by linarith)
  change max ‖(0:ℝ)‖ ‖ambientVerticalSpeed p‖ ≤ 1
  rw [norm_zero,Real.norm_eq_abs,abs_of_nonneg hV]
  exact max_le (by norm_num) h₁

theorem ambientVerticalField_zero : ambientVerticalField (0:Plane)=0 := by
  ext <;> simp [ambientVerticalField,ambientVerticalSpeed,radialSq]

def actualAmbientVerticalSmoothField : SmoothVectorField Plane Plane := by
  let g : Plane→ModelProd Plane Plane := fun p => (p,ambientVerticalField p)
  have hg : ContMDiff IP (IP).tangent ∞ g := by
    change ContMDiff IP ((IP).prod IP) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk ambientVerticalField_smooth).contMDiff
  exact ⟨ambientVerticalField,contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hg⟩

def actualPunctureCenterFallback : PuncturedPlane :=
  ⟨(1,0),fun h=>one_ne_zero (congrArg Prod.fst h)⟩

def actualPuncturedSmoothField : SmoothVectorField Plane PuncturedPlane :=
  actualOpenRestrictedSmoothField actualAmbientVerticalSmoothField puncturedPlaneOpen actualPunctureCenterFallback

def rescaling (p : Plane) : ℝ := (1+radialSq p)/radialSq p

def planeDyDx : Plane[⋀^Fin 2]→L[ℝ]ℝ :=
  realCovectorWedge (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)

def actualPuncturedForm : Form Plane PuncturedPlane 2 := fun p=>rescaling p.val • planeDyDx

theorem actualPuncturedForm_eval (p : PuncturedPlane) (u v : Plane) :
    Form.eval₂ actualPuncturedForm p u v=rescaling p.val*(u.2*v.1-v.2*u.1) := by
  change (rescaling p.val • planeDyDx) ![u,v]=_
  rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul,planeDyDx,realCovectorWedge_eval]
  rfl

private theorem puncturedChart_val (p q : PuncturedPlane) : chartAt Plane p q=q.val := rfl

private theorem puncturedChart_inv_val (p : PuncturedPlane) {y : Plane}
    (hy : y∈(chartAt Plane p).target) : ((chartAt Plane p).symm y).val=y :=
  (puncturedChart_val p ((chartAt Plane p).symm y)).symm.trans ((chartAt Plane p).right_inv hy)

private theorem puncturedChart_inv_mfderiv (p : PuncturedPlane) {y : Plane}
    (hy : y∈(chartAt Plane p).target) :
    (show Plane→L[ℝ]Plane from mfderiv IP IP (chartAt Plane p).symm y)=
      ContinuousLinearMap.id ℝ Plane := by
  let c := chartAt Plane p
  let j : PuncturedPlane→Plane := Subtype.val
  let D : Plane→L[ℝ]Plane := mfderiv IP IP c.symm y
  have hEq : j ∘ c.symm =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hy) (fun _ h => puncturedChart_inv_val p h)
  have hJ : MDifferentiableAt IP IP j (c.symm y) :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hI := ((contMDiffOn_chart_symm (I:=IP) (n:=∞) y hy).contMDiffAt
    (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hh := mfderiv_comp y hJ hI
  change (show Plane→L[ℝ]Plane from mfderiv IP IP (j ∘ c.symm) y)=
    (show Plane→L[ℝ]Plane from mfderiv IP IP j (c.symm y)).comp D at hh
  rw [hEq.mfderiv_eq,mfderiv_id,actualOpenInclusion_mfderiv_identity puncturedPlaneOpen (c.symm y),
    ContinuousLinearMap.id_comp] at hh
  exact hh.symm

theorem actualPuncturedForm_smooth : Form.IsSmooth actualPuncturedForm := by
  intro p
  let c := chartAt Plane p
  have hR (y : Plane) (hy : y∈c.target) : 0<radialSq y := by
    have hN : (c.symm y).val≠0 := (c.symm y).property
    exact radialSq_pos (puncturedChart_inv_val p hy ▸ hN)
  have hs : ContDiffOn ℝ ∞ rescaling c.target :=
    (contDiffOn_const.add radialSq_smooth.contDiffOn).div radialSq_smooth.contDiffOn
      (fun y hy=>ne_of_gt (hR y hy))
  have h := hs.smul (contDiffOn_const (c:=planeDyDx))
  apply h.congr
  intro y hy
  let L : Plane→L[ℝ]Plane := mfderiv IP IP c.symm y
  have hL : L=ContinuousLinearMap.id ℝ Plane := puncturedChart_inv_mfderiv p hy
  change (actualPuncturedForm (c.symm y)).compContinuousLinearMap L = rescaling y • planeDyDx
  rw [hL]
  change (rescaling (c.symm y).val • planeDyDx).compContinuousLinearMap (ContinuousLinearMap.id ℝ Plane)=_
  rw [puncturedChart_inv_val p hy]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem actualPuncturedForm_closed : Form.IsClosed actualPuncturedForm := by
  intro p y _
  let T : Plane[⋀^Fin 3]→L[ℝ]ℝ :=
    extDerivWithin (Form.inChart actualPuncturedForm p) (chartAt Plane p).target y
  change T=0
  apply ContinuousAlternatingMap.ext
  intro v
  have h : ¬LinearIndependent ℝ v := by
    intro hV
    have hN := hV.fintype_card_le_finrank
    simp [Module.finrank_prod] at hN
  exact T.toAlternatingMap.map_linearDependent v h

theorem actualPuncturedForm_nondegenerate : Form.IsNondegenerate actualPuncturedForm := by
  intro p w hw
  let u : Plane := w
  have hR := radialSq_pos (show p.val≠0 from p.property)
  have hρ : rescaling p.val≠0 := div_ne_zero (by linarith) (ne_of_gt hR)
  have h2 := hw (1,0)
  change Form.eval₂ actualPuncturedForm p u (1,0)=0 at h2
  rw [actualPuncturedForm_eval] at h2
  change rescaling p.val*(u.2*1-(0:ℝ)*u.1)=0 at h2
  rw [mul_one,zero_mul,sub_zero] at h2
  have h₂ := (mul_eq_zero.mp h2).resolve_left hρ
  have h1 := hw (0,1)
  change Form.eval₂ actualPuncturedForm p u (0,1)=0 at h1
  rw [actualPuncturedForm_eval] at h1
  change rescaling p.val*(u.2*0-(1:ℝ)*u.1)=0 at h1
  rw [mul_zero,one_mul,zero_sub] at h1
  have h₁ := neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hρ)
  exact (Prod.ext h₁ h₂ : u=0)

def actualPuncturedSymplecticForm : SymplecticForm Plane PuncturedPlane :=
  ⟨actualPuncturedForm,actualPuncturedForm_smooth,actualPuncturedForm_closed,
    actualPuncturedForm_nondegenerate⟩

theorem puncturedProjection_hasMFDerivAt (p : PuncturedPlane) :
    HasMFDerivAt IP IR puncturedPlaneProjection p (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  let j : PuncturedPlane→Plane := Subtype.val
  have h0 : MDifferentiableAt IP IP j p :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hJ : HasMFDerivAt IP IP j p (ContinuousLinearMap.id ℝ Plane) :=
    h0.hasMFDerivAt.congr_mfderiv (actualOpenInclusion_mfderiv_identity puncturedPlaneOpen p)
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt).comp p hJ
  change HasMFDerivAt IP IR puncturedPlaneProjection p
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.id ℝ Plane)) at h1
  exact h1.congr_mfderiv (ContinuousLinearMap.comp_id (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem actualPuncturedHamiltonian_equation :
    IsHamiltonianVectorField actualPuncturedSymplecticForm puncturedPlaneProjection actualPuncturedSmoothField := by
  have hf : ContMDiff IP IR ∞ (Prod.fst:Plane→ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff
  refine ⟨hf.comp contMDiff_subtype_val,?_⟩
  intro p u
  let v : Plane := u
  have hR := radialSq_pos (show p.val≠0 from p.property)
  have hPS : 0<1+radialSq p.val := by linarith
  have hMul : rescaling p.val*ambientVerticalSpeed p.val=1 := by
    dsimp only [rescaling,ambientVerticalSpeed]
    field_simp [ne_of_gt hR,ne_of_gt hPS]
  have hd : (show Plane→L[ℝ]ℝ from mfderiv IP IR puncturedPlaneProjection p)=
      ContinuousLinearMap.fst ℝ ℝ ℝ := (puncturedProjection_hasMFDerivAt p).mfderiv
  change Form.eval₂ actualPuncturedForm p (ambientVerticalField p.val) v =
    (show Plane→L[ℝ]ℝ from mfderiv IP IR puncturedPlaneProjection p) v
  rw [actualPuncturedForm_eval]
  change rescaling p.val*(ambientVerticalSpeed p.val*v.1-v.2*0)=_
  rw [mul_zero,sub_zero,←mul_assoc,hMul,one_mul]
  exact (DFunLike.congr_fun hd v).symm

def actualPuncturedHamiltonianData : ActualJointHamiltonianData 1 Plane PuncturedPlane := by
  refine ⟨actualPuncturedSymplecticForm,fun _=>puncturedPlaneProjection,fun _=>actualPuncturedSmoothField,
    fun _=>actualPuncturedHamiltonian_equation,?_⟩
  intro p i j
  have h := actualJointHamiltonianVector_unique actualPuncturedSymplecticForm puncturedPlaneProjection p
    _ (actualPuncturedHamiltonian_equation.2 p)
  unfold actualJointPoissonValue
  rw [←h]
  change Form.eval₂ actualPuncturedForm p (ambientVerticalField p.val) (ambientVerticalField p.val)=0
  rw [actualPuncturedForm_eval,sub_self,mul_zero]

theorem actualPunctured_jointMap_all_regular (p : PuncturedPlane) :
    Surjective (mfderiv IP IJ (actualJointIntegralMap actualPuncturedHamiltonianData.f) p) := by
  let L : ℝ→L[ℝ](Fin 1→ℝ) := ContinuousLinearMap.pi (fun _=>ContinuousLinearMap.id ℝ ℝ)
  have hd := (L.hasFDerivAt.hasMFDerivAt).comp p (puncturedProjection_hasMFDerivAt p)
  have he : (show Plane→L[ℝ](Fin 1→ℝ) from
      mfderiv IP IJ (actualJointIntegralMap actualPuncturedHamiltonianData.f) p)=
      L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := hd.mfderiv
  let D : Plane→L[ℝ](Fin 1→ℝ) := mfderiv IP IJ (actualJointIntegralMap actualPuncturedHamiltonianData.f) p
  change Surjective D
  have hD : D=L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := he
  rw [hD]
  intro b
  refine ⟨(b 0,0),?_⟩
  funext i
  exact congrArg b (Fin.eq_zero i).symm

#print axioms ambientVerticalField_smooth
#print axioms ambientVerticalField_bound
#print axioms actualPuncturedSymplecticForm
#print axioms actualPuncturedHamiltonian_equation
#print axioms actualPunctured_jointMap_all_regular
end CannasHarness.Smooth.Ch18PuncturedPlane
