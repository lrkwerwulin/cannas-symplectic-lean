import CannasHarness.Chapter11HoferNativeTransverseDifferenceOperator
import CannasHarness.Chapter11HoferNativeCylindricalAlmostComplex

/-! The actual two lifted disks in one genuine target chart. No
chart or locally inverse function is assumed: the target chart
is centered at their original common target projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15800000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeBoundary
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "P" => CylinderModel
local notation "V" => (ℝ×E)
local notation "IP" => 𝓘(ℝ,P)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => ModelWithCorners.prod IR IE
local notation "IPP" => 𝓘(ℝ,P×P)

def nativeHoferActualLiftInFixedChart (p : M) (a : P→ℝ) (u : P→M) : P→V :=
  fun x=>(a x,extChartAt IE p (u x))

def nativeHoferActualCommonChartDifference (p : M) (a b : P→ℝ) (u v : P→M) : P×P→V :=
  fun q=>nativeHoferActualLiftInFixedChart (E:=E) p a u q.1 -
    nativeHoferActualLiftInFixedChart (E:=E) p b v q.2

def nativeHoferActualCommonChartWindow (p : M) (A B : Set P) (u v : P→M) : Set (P×P) :=
  (A∩u ⁻¹' (extChartAt IE p).source)×ˢ(B∩v ⁻¹' (extChartAt IE p).source)

theorem native_hofer_actual_lift_in_true_meeting_chart_derivative
    (a : P→ℝ) (u : P→M) (x : P) (p : M) (hp : u x=p)
    (ha : DifferentiableAt ℝ a x) (hu : MDifferentiableAt IP IE u x) :
    HasFDerivAt (nativeHoferActualLiftInFixedChart (E:=E) p a u)
      (show P→L[ℝ]V from mfderiv IP IV (fun z=>(a z,u z)) x) x := by
  subst p
  let χ := extChartAt IE (u x)
  let w : P→E := χ∘u
  have hχ : MDifferentiableAt IE IE χ (u x) :=
    (contMDiffAt_extChartAt (I:=IE) (n:=∞)).mdifferentiableAt (by simp)
  have hχD : (show E→L[ℝ]E from mfderiv IE IE χ (u x))=ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self
  have hWD : fderiv ℝ w x=(show P→L[ℝ]E from mfderiv IP IE u x) := by
    have hF : (show P→L[ℝ]E from mfderiv IP IE w x)=fderiv ℝ w x := mfderiv_eq_fderiv
    have hC : (show P→L[ℝ]E from mfderiv IP IE w x)=
        (show E→L[ℝ]E from mfderiv IE IE χ (u x)).comp
          (show P→L[ℝ]E from mfderiv IP IE u x) :=
      mfderiv_comp x hχ hu
    calc
      _=_ := hF.symm
      _=_ := hC
      _=_ := by rw [hχD,ContinuousLinearMap.id_comp]
  have hm : HasFDerivAt w (show P→L[ℝ]E from mfderiv IP IE u x) x := by
    rw [←hWD]
    exact (hχ.comp x hu).differentiableAt.hasFDerivAt
  let D : P→L[ℝ]V := (fderiv ℝ a x).prod (mfderiv IP IE u x)
  have hD : D=(show P→L[ℝ]V from mfderiv IP IV (fun z=>(a z,u z)) x) := by
    apply ContinuousLinearMap.ext
    intro z
    exact (native_symplectization_product_actual_derivative u a x z hu ha).symm
  rw [←hD]
  exact ha.hasFDerivAt.prodMk hm

theorem native_hofer_actual_lift_in_fixed_chart_contDiffOn
    (p : M) (a : P→ℝ) (u : P→M) {A : Set P}
    (ha : ContDiffOn ℝ ∞ a A) (hu : ContMDiffOn IP IE ∞ u A) :
    ContDiffOn ℝ ∞ (nativeHoferActualLiftInFixedChart (E:=E) p a u)
      (A∩u ⁻¹' (extChartAt IE p).source) := by
  let χ := extChartAt IE p
  have hc : ContMDiffOn IE IE ∞ χ χ.source := by
    change ContMDiffOn IE IE ∞ (extChartAt IE p) (extChartAt IE p).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  exact (ha.mono inter_subset_left).prodMk
    (hc.comp (hu.mono inter_subset_left) (fun _ hz=>hz.2)).contDiffOn

omit [IsManifold IE ∞ M] in
theorem native_hofer_actual_common_chart_zero_iff_two_lifted_points_equal
    (p : M) (a b : P→ℝ) (u v : P→M) (q : P×P)
    (hu : u q.1∈(extChartAt IE p).source) (hv : v q.2∈(extChartAt IE p).source) :
    nativeHoferActualCommonChartDifference (E:=E) p a b u v q=0 ↔
      (a q.1,u q.1)=(b q.2,v q.2) := by
  let χ := extChartAt IE p
  change (a q.1,χ (u q.1))-(b q.2,χ (v q.2))=(0:V) ↔_
  rw [sub_eq_zero]
  constructor
  · intro h
    exact Prod.ext (congrArg (Prod.fst : V→ℝ) h) (χ.injOn hu hv (congrArg (Prod.snd : V→E) h))
  · intro h
    exact congrArg (fun z : ℝ×M=>(z.1,χ z.2)) h

theorem actual_native_hofer_two_transverse_lifted_disks_unique_real_local_intersection
    [FiniteDimensional ℝ E] (hDim : Module.finrank ℝ E=3)
    {A B : Set P} (hA : IsOpen A) (hB : IsOpen B)
    (a b : P→ℝ) (u v : P→M) (x y : P) (hx : x∈A) (hy : y∈B)
    (ha : ContDiffOn ℝ ∞ a A) (hb : ContDiffOn ℝ ∞ b B)
    (hu : ContMDiffOn IP IE ∞ u A) (hv : ContMDiffOn IP IE ∞ v B)
    (hSame : (a x,u x)=(b y,v y))
    (hI : Injective (mfderiv IP IV (fun w=>(a w,u w)) x))
    (hJ : Injective (mfderiv IP IV (fun w=>(b w,v w)) y))
    (hTr : Disjoint (mfderiv IP IV (fun w=>(a w,u w)) x).toLinearMap.range
      (mfderiv IP IV (fun w=>(b w,v w)) y).toLinearMap.range) :
    let Δ := nativeHoferActualCommonChartDifference (E:=E) (u x) a b u v
    ∃ e : PartialDiffeomorph IPP 𝓘(ℝ,V) (P×P) V ∞,
      (x,y)∈e.source ∧
      e.source⊆nativeHoferActualCommonChartWindow (E:=E) (u x) A B u v ∧
      (e : P×P→V)=Δ ∧ (0:V)∈e.target ∧ e.symm 0=(x,y) ∧
      ∀ q∈e.source, (Δ q=0↔q=(x,y)) ∧ ((a q.1,u q.1)=(b q.2,v q.2)↔q=(x,y)) := by
  let χ := extChartAt IE (u x)
  let S := A∩u ⁻¹' χ.source
  let T := B∩v ⁻¹' χ.source
  let f := nativeHoferActualLiftInFixedChart (E:=E) (u x) a u
  let g := nativeHoferActualLiftInFixedChart (E:=E) (u x) b v
  let D : P→L[ℝ]V := mfderiv IP IV (fun w=>(a w,u w)) x
  let F : P→L[ℝ]V := mfderiv IP IV (fun w=>(b w,v w)) y
  have hO : IsOpen χ.source := isOpen_extChartAt_source (I:=IE) (u x)
  have hs : IsOpen S := hu.continuousOn.isOpen_inter_preimage hA hO
  have ht : IsOpen T := hv.continuousOn.isOpen_inter_preimage hB hO
  have hUx : u x∈χ.source := mem_extChartAt_source (I:=IE) (u x)
  have hVx : v y=u x := (congrArg Prod.snd hSame).symm
  have hVy : v y∈χ.source := hVx.symm ▸ hUx
  have hxs : x∈S := ⟨hx,hUx⟩
  have hyt : y∈T := ⟨hy,hVy⟩
  have hf : ContDiffOn ℝ ∞ f S := native_hofer_actual_lift_in_fixed_chart_contDiffOn (u x) a u ha hu
  have hg : ContDiffOn ℝ ∞ g T := native_hofer_actual_lift_in_fixed_chart_contDiffOn (u x) b v hb hv
  have hDf : HasFDerivAt f D x :=
    native_hofer_actual_lift_in_true_meeting_chart_derivative a u x (u x) rfl
      ((ha.contDiffAt (hA.mem_nhds hx)).differentiableAt (by simp))
      ((hu.contMDiffAt (hA.mem_nhds hx)).mdifferentiableAt (by simp))
  have hDg : HasFDerivAt g F y :=
    native_hofer_actual_lift_in_true_meeting_chart_derivative b v y (u x) hVx
      ((hb.contDiffAt (hB.mem_nhds hy)).differentiableAt (by simp))
      ((hv.contMDiffAt (hB.mem_nhds hy)).mdifferentiableAt (by simp))
  have hfg : f x=g y := congrArg (fun z : ℝ×M=>(z.1,χ z.2)) hSame
  have hdim : Module.finrank ℝ (P×P)=Module.finrank ℝ V := by
    change Module.finrank ℝ ((ℝ×ℝ)×(ℝ×ℝ))=Module.finrank ℝ (ℝ×E)
    simp [Module.finrank_prod,hDim]
  obtain ⟨e,he,heS,heEq,heTar,heInv,heUnique⟩ :=
    native_hofer_actual_transverse_difference_open_smooth_inverse_and_unique_pair hdim hs ht hxs hyt
      hf hg hDf hDg hI hJ hTr hfg
  exact ⟨e,he,heS,heEq,heTar,heInv,fun q hq=>⟨heUnique q hq,
    ((native_hofer_actual_common_chart_zero_iff_two_lifted_points_equal (u x) a b u v q
      (heS hq).1.2 (heS hq).2.2).symm).trans (heUnique q hq)⟩⟩

#print axioms native_hofer_actual_lift_in_true_meeting_chart_derivative
#print axioms native_hofer_actual_lift_in_fixed_chart_contDiffOn
#print axioms native_hofer_actual_common_chart_zero_iff_two_lifted_points_equal
#print axioms actual_native_hofer_two_transverse_lifted_disks_unique_real_local_intersection
end CannasHarness.Smooth.Ch11HoferNativeIntersection
