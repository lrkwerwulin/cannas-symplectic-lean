import CannasHarness.Chapter30ActualCInfinitySplitProjectionChart

/-! The restriction of a genuine split projection chart to a
literal level is an actual chart in the inherited subtype topology.
The inverse lifts smoothly to the ambient manifold throughout
the actual open chart target. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas

abbrev ActualNativeFixedLevel {M F : Type*} (f : M→F) (c : F) := {x : M // f x=c}

def actualFixedLevelAxis {F K : Type*} (c : F) (z : K) : F×K := (c,z)

section Topological

variable {M F K : Type*} [TopologicalSpace M] [TopologicalSpace F] [TopologicalSpace K]
  (f : M→F) (c : F) (a : OpenPartialHomeomorph M (F×K))
  (hFirst : ∀ x : M,x∈a.source → (a x).1=f x)

include hFirst in
private theorem level_axis_eq_chart (x : ActualNativeFixedLevel f c) (hx : x.val∈a.source) :
    actualFixedLevelAxis c (a x.val).2=a x.val :=
  Prod.ext ((hFirst x.val hx).trans x.property).symm rfl

/-- The ordinary totalized inverse of a partial level chart.
The default point is used only outside the genuine open target. -/
def actualFixedLevelChartInverse (p : ActualNativeFixedLevel f c) (k : K) :
    ActualNativeFixedLevel f c := by
  classical
  exact if hk : actualFixedLevelAxis c k∈a.target then
      ⟨a.symm (actualFixedLevelAxis c k),by
        have h := (hFirst (a.symm (actualFixedLevelAxis c k)) (a.map_target hk)).symm
        rw [a.right_inv hk] at h
        exact h⟩
    else p

theorem actual_fixed_level_chart_inverse_coe
    (p : ActualNativeFixedLevel f c) (k : K) (hk : actualFixedLevelAxis c k∈a.target) :
    (actualFixedLevelChartInverse f c a hFirst p k).val =
      a.symm (actualFixedLevelAxis c k) := by
  classical
  simp only [actualFixedLevelChartInverse,dif_pos hk]

/-- Actual chart on the inherited level subtype. -/
def actualFixedLevelLocalChart (p : ActualNativeFixedLevel f c) :
    OpenPartialHomeomorph (ActualNativeFixedLevel f c) K := by
  let C : Set (ActualNativeFixedLevel f c) := Subtype.val ⁻¹' a.source
  let V : Set K := actualFixedLevelAxis c ⁻¹' a.target
  let u : ActualNativeFixedLevel f c→K := fun x=>(a x.val).2
  let v := actualFixedLevelChartInverse f c a hFirst p
  have hA : Continuous (actualFixedLevelAxis (K:=K) c) := continuous_const.prodMk continuous_id
  have hEq (k : K) (hk : k∈V) : (v k).val=a.symm (actualFixedLevelAxis c k) :=
    actual_fixed_level_chart_inverse_coe f c a hFirst p k hk
  have hMap (x : ActualNativeFixedLevel f c) (hx : x∈C) : u x∈V := by
    change actualFixedLevelAxis c (a x.val).2∈a.target
    rw [level_axis_eq_chart f c a hFirst x hx]
    exact a.map_source hx
  refine
    { toFun := u
      invFun := v
      source := C
      target := V
      map_source' := fun x hx=>hMap x hx
      map_target' := fun k hk=>?_
      left_inv' := fun x hx=>?_
      right_inv' := fun k hk=>?_
      open_source := a.open_source.preimage continuous_subtype_val
      open_target := a.open_target.preimage hA
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · change (v k).val∈a.source
    rw [hEq k hk]
    exact a.map_target hk
  · apply Subtype.ext
    rw [hEq (u x) (hMap x hx)]
    change a.symm (actualFixedLevelAxis c (a x.val).2)=x.val
    rw [level_axis_eq_chart f c a hFirst x hx]
    exact a.left_inv hx
  · exact congrArg Prod.snd ((congrArg a (hEq k hk)).trans (a.right_inv hk))
  · have h := a.continuousOn_toFun.comp continuous_subtype_val.continuousOn
        (fun _ hx=>hx : MapsTo Subtype.val C a.source)
    exact continuous_snd.comp_continuousOn h
  · apply (show IsInducing (Subtype.val : ActualNativeFixedLevel f c→M) from IsInducing.subtypeVal).continuousOn_iff.mpr
    exact (a.continuousOn_invFun.comp hA.continuousOn
      (fun _ hk=>hk : MapsTo (actualFixedLevelAxis c) V a.target)).congr (fun k hk=>hEq k hk)

theorem actual_fixed_level_local_chart_mem_source
    (p : ActualNativeFixedLevel f c) (hp : p.val∈a.source) :
    p∈(actualFixedLevelLocalChart f c a hFirst p).source := hp
end Topological

section Native

variable {E F K M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "IE" => 𝓘(ℝ,E)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => 𝓘(ℝ,F×K)

theorem actual_fixed_level_axis_smooth (c : F) :
    ContMDiff IK IP ∞ (actualFixedLevelAxis (K:=K) c) :=
  ((contDiff_const : ContDiff ℝ ∞ (fun _ : K=>c)).prodMk
    (contDiff_id : ContDiff ℝ ∞ (id : K→K))).contMDiff

theorem actual_fixed_level_axis_snd_smooth :
    ContMDiff IP IK ∞ (Prod.snd : F×K→K) :=
  (ContinuousLinearMap.snd ℝ F K).contMDiff

theorem actual_fixed_level_local_chart_lifted_inverse
    (f : M→F) (c : F) (a : PartialDiffeomorph IE IP M (F×K) ∞)
    (hFirst : ∀ x : M, x∈a.source → (a x).1=f x)
    (p : ActualNativeFixedLevel f c) :
    ContMDiffOn IK IE ∞
      ((Subtype.val : ActualNativeFixedLevel f c→M) ∘
        (actualFixedLevelLocalChart f c a.toOpenPartialHomeomorph hFirst p).symm)
      (actualFixedLevelLocalChart f c a.toOpenPartialHomeomorph hFirst p).target := by
  let d := actualFixedLevelLocalChart f c a.toOpenPartialHomeomorph hFirst p
  have hMaps : MapsTo (actualFixedLevelAxis (K:=K) c) d.target a.target := fun _ hk=>hk
  have h : ContMDiffOn IK IE ∞ ((a.symm : F×K→M) ∘ actualFixedLevelAxis c) d.target :=
    a.contMDiffOn_invFun.comp (actual_fixed_level_axis_smooth (K:=K) c).contMDiffOn hMaps
  exact h.congr (fun k hk=>actual_fixed_level_chart_inverse_coe f c a.toOpenPartialHomeomorph hFirst p k hk)

theorem actual_fixed_level_ambient_forward_smooth
    (a : PartialDiffeomorph IE IP M (F×K) ∞) :
    ContMDiffOn IE IK ∞ ((Prod.snd : F×K→K)∘a) a.source :=
  actual_fixed_level_axis_snd_smooth.comp_contMDiffOn a.contMDiffOn_toFun
end Native

#print axioms actualFixedLevelLocalChart
#print axioms actual_fixed_level_local_chart_mem_source
#print axioms actual_fixed_level_local_chart_lifted_inverse
#print axioms actual_fixed_level_ambient_forward_smooth
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
