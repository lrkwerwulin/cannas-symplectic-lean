import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! A true tangent lift on the actual round sphere comes from
differentiating its smooth radial retraction. The inverse property
is only used on the actual tangent hyperplane. Smoothness of a
section and continuity of the lifted fiber map are in the true
tangent-bundle topology, not the product of unmarked coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 480000
noncomputable section
open Set Metric Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeSphereTangentLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n : ℕ} [Fact (Module.finrank ℝ H=n+1)]
local notation "S" => Metric.sphere (0:H) 1
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "IV" => 𝓘(ℝ,V)
local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TS" => TangentBundle IV S
local notation "TA" => TangentBundle IH H

private def unitPuncture : TopologicalSpace.Opens H :=
  ⟨{x : H|x≠0},isClosed_singleton.isOpen_compl⟩

private theorem scaled_inv_norm_mem_unit {x : H} (hx : x≠0) :
    ‖x‖⁻¹ • x∈S := by
  rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

def nativeHoferUnitNormalize (p₀ : S) (x : H) : S := by
  classical
  exact if hx : x≠0 then ⟨‖x‖⁻¹ • x,scaled_inv_norm_mem_unit hx⟩ else p₀

theorem native_hofer_unit_normalize_coe (p₀ : S) (p : S) :
    nativeHoferUnitNormalize p₀ p.val=p := by
  apply Subtype.ext
  have hp : p.val≠0 := ne_zero_of_mem_unit_sphere p
  have hn : ‖p.val‖=1 := mem_sphere_zero_iff_norm.mp p.property
  simp [nativeHoferUnitNormalize,hp,hn]

theorem native_hofer_unit_normalize_smoothOn (p₀ : S) :
    ContMDiffOn IH IV ∞ (nativeHoferUnitNormalize p₀) {x : H|x≠0} := by
  let U : TopologicalSpace.Opens H := unitPuncture
  let i : U→H := Subtype.val
  have hi : ContMDiff IH IH ∞ i := contMDiff_subtype_val
  let f := fun x : U=>‖i x‖⁻¹ • i x
  have hf : ContMDiff IH IH ∞ f := by
    intro x
    have hx : i x≠0 := x.property
    have hN : ContMDiffAt IH IR ∞ (fun y : U=>‖i y‖) x :=
      ((contDiffAt_norm ℝ hx).contMDiffAt).comp x hi.contMDiffAt
    have hn : ‖i x‖≠0 := norm_ne_zero_iff.mpr hx
    exact (hN.inv₀ hn).smul hi.contMDiffAt
  let g : U→S := Set.codRestrict f S (fun x=>scaled_inv_norm_mem_unit x.property)
  have hg : ContMDiff IH IV ∞ g := hf.codRestrict_sphere _
  have hEq : g=(fun x : U=>nativeHoferUnitNormalize p₀ x.val) := by
    funext x
    apply Subtype.ext
    have hx : x.val≠0 := x.property
    simp [g,f,i,nativeHoferUnitNormalize,hx]
  rw [hEq] at hg
  intro x hx
  let y : U := ⟨x,hx⟩
  exact ((contMDiffAt_subtype_iff (U:=U) (f:=nativeHoferUnitNormalize p₀) (x:=y)).mp (hg y)).contMDiffWithinAt

def nativeHoferSpherePush (p : S) : V→L[ℝ]H :=
  mfderiv IV IH ((↑) : S→H) p

def nativeHoferSphereLift (p₀ : S) (p : S) : H→L[ℝ]V :=
  mfderiv IH IV (nativeHoferUnitNormalize p₀) p.val

theorem native_hofer_sphere_lift_push (p₀ : S) (p : S) (v : V) :
    nativeHoferSphereLift p₀ p (nativeHoferSpherePush p v)=v := by
  let i : S→H := Subtype.val
  have hi : ContMDiff IV IH ∞ i := contMDiff_coe_sphere (n:=n)
  have hOpen : IsOpen {x : H|x≠0} := isClosed_singleton.isOpen_compl
  have hp : p.val∈{x : H|x≠0} := ne_zero_of_mem_unit_sphere p
  have hN := ((native_hofer_unit_normalize_smoothOn (n:=n) p₀ p.val hp).contMDiffAt
    (hOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hD := mfderiv_comp p hN (hi.mdifferentiableAt (by simp))
  have hI : nativeHoferUnitNormalize p₀∘i=id :=
    funext (native_hofer_unit_normalize_coe p₀)
  rw [hI,mfderiv_id] at hD
  exact (congrArg (fun A : V→L[ℝ]V=>A v) hD).symm

theorem native_hofer_sphere_push_orthogonal (p : S) (v : V) :
    inner ℝ p.val (nativeHoferSpherePush p v)=0 := by
  have hv : nativeHoferSpherePush p v∈(ℝ ∙ (p.val:H))ᗮ := by
    rw [←range_mfderiv_coe_sphere (n:=n) p]
    exact ⟨v,rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv

theorem native_hofer_sphere_push_lift_of_orthogonal (p₀ : S) (p : S) (w : H)
    (hw : inner ℝ p.val w=0) :
    nativeHoferSpherePush (n:=n) p (nativeHoferSphereLift (n:=n) p₀ p w)=w := by
  have hm : w∈(ℝ ∙ (p.val:H))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw
  rw [←range_mfderiv_coe_sphere (n:=n) p] at hm
  obtain ⟨v,hv⟩ := hm
  change nativeHoferSpherePush (n:=n) p v=w at hv
  rw [←hv,native_hofer_sphere_lift_push (n:=n)]

private theorem native_hofer_normalize_true_tangentMap_smoothOn (p₀ : S) :
    ContMDiffOn (IH).tangent (IV).tangent ∞ (tangentMap IH IV (nativeHoferUnitNormalize p₀))
      {w : TA|w.proj≠0} := by
  have hOpen : IsOpen {x : H|x≠0} := isClosed_singleton.isOpen_compl
  have h := (native_hofer_unit_normalize_smoothOn (n:=n) p₀).contMDiffOn_tangentMapWithin
    (m:=∞) (by simp) hOpen.uniqueMDiffOn
  refine h.congr ?_
  intro w hw
  have hp : w.proj∈{x : H|x≠0} := hw
  have hD := mfderivWithin_of_isOpen (I:=IH) (I':=IV) (f:=nativeHoferUnitNormalize p₀) hOpen hp
  change (⟨nativeHoferUnitNormalize p₀ w.proj,mfderiv IH IV (nativeHoferUnitNormalize p₀) w.proj w.2⟩ : TS)=
    ⟨nativeHoferUnitNormalize p₀ w.proj,mfderivWithin IH IV (nativeHoferUnitNormalize p₀)
      {x : H|x≠0} w.proj w.2⟩
  rw [hD]

theorem native_hofer_sphere_lift_section_smooth (p₀ : S) (X : S→H)
    (hX : ContMDiff IV IH ∞ X) :
    ContMDiff IV (IV).tangent ∞ (fun p : S=>(⟨p,nativeHoferSphereLift p₀ p (X p)⟩ : TS)) := by
  let i : S→H := Subtype.val
  have hi : ContMDiff IV IH ∞ i := contMDiff_coe_sphere (n:=n)
  let g : S→TA := fun p=>⟨p.val,X p⟩
  have hg : ContMDiff IV (IH).tangent ∞ g := by
    letI : ChartedSpace (ModelProd H H) (ModelProd H H) :=
      chartedSpaceSelf (ModelProd H H)
    let f : S→ModelProd H H := fun p => (i p,X p)
    have hPair : ContMDiff IV (IH).tangent ∞ f := by
      convert! hi.prodMk hX
      rw [chartedSpaceSelf_prod]
      rfl
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I:=IH) (n:=∞)).comp hPair
  have ht := (native_hofer_normalize_true_tangentMap_smoothOn (n:=n) p₀).comp_contMDiff hg
    (fun p=>ne_zero_of_mem_unit_sphere p)
  refine ht.congr ?_
  intro p
  change (⟨p,nativeHoferSphereLift p₀ p (X p)⟩ : TS)=
    ⟨nativeHoferUnitNormalize p₀ p.val,nativeHoferSphereLift p₀ p (X p)⟩
  simp [native_hofer_unit_normalize_coe]

def nativeHoferSphereLiftedEndomorphism (p₀ : S) (J : H→L[ℝ]H) (p : S) : V→L[ℝ]V :=
  (nativeHoferSphereLift p₀ p).comp (J.comp (nativeHoferSpherePush p))

theorem native_hofer_sphere_lifted_endomorphism_continuous (p₀ : S) (J : H→L[ℝ]H) :
    Continuous (fun w : TS=>(⟨w.proj,nativeHoferSphereLiftedEndomorphism p₀ J w.proj w.2⟩ : TS)) := by
  let i : S→H := Subtype.val
  have hi : ContMDiff IV IH ∞ i := contMDiff_coe_sphere (n:=n)
  let t : TS→TA := tangentMap IV IH i
  have ht : Continuous t := hi.continuous_tangentMap (by simp)
  let q := (tangentBundleModelSpaceHomeomorph IH : TA→H×H)∘t
  have hq : Continuous q := (tangentBundleModelSpaceHomeomorph IH).continuous.comp ht
  let g : TS→TA := (tangentBundleModelSpaceHomeomorph IH).symm∘
    (fun w=>((q w).1,J (q w).2))
  have hg : Continuous g := (tangentBundleModelSpaceHomeomorph IH).symm.continuous.comp
    (hq.fst.prodMk (J.continuous.comp hq.snd))
  have h := (native_hofer_normalize_true_tangentMap_smoothOn (n:=n) p₀).continuousOn.comp_continuous hg
    (fun w=>ne_zero_of_mem_unit_sphere w.proj)
  apply h.congr
  intro w
  change (⟨nativeHoferUnitNormalize p₀ w.proj.val,nativeHoferSphereLiftedEndomorphism p₀ J w.proj w.2⟩ : TS)=
    ⟨w.proj,nativeHoferSphereLiftedEndomorphism p₀ J w.proj w.2⟩
  simp [native_hofer_unit_normalize_coe]

#print axioms native_hofer_unit_normalize_smoothOn
#print axioms native_hofer_sphere_lift_push
#print axioms native_hofer_sphere_push_lift_of_orthogonal
#print axioms native_hofer_sphere_lift_section_smooth
#print axioms native_hofer_sphere_lifted_endomorphism_continuous
end CannasHarness.Smooth.Ch11HoferNativeSphereTangentLift
