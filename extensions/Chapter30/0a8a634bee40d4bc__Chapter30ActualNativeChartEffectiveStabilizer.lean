import CannasHarness.Chapter30ActualFaithfulLinearQuotient
import CannasHarness.Chapter30ActualIsotropyChartEquivariantHomeomorph

/-! The literal native derivative gives a group homomorphism
into continuous linear automorphisms. Its kernel is the
ineffective kernel of the *actual* original local action germ.
The faithful quotient acts on the true invariant open linear
target, not a replacement vector action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
noncomputable section
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
open Ch30FiniteStabilizerChart Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart

variable {H E L : Type*} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

variable (x : L) (hs : ∀ a : MulAction.stabilizer H x,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : L=>a.val•y))

def actualNativeStabilizerLinearEquiv (a : MulAction.stabilizer H x) : E≃L[ℝ]E :=
  ContinuousLinearEquiv.equivOfInverse' (actualStabilizerNativeJet x a) (actualStabilizerNativeJet x a⁻¹)
    (by rw [←actual_stabilizer_jet_mul x hs, mul_inv_cancel,actual_stabilizer_jet_one])
    (by rw [←actual_stabilizer_jet_mul x hs, inv_mul_cancel,actual_stabilizer_jet_one])

def actualNativeStabilizerLinearRep : (MulAction.stabilizer H x)→*(E≃L[ℝ]E) where
  toFun := actualNativeStabilizerLinearEquiv x hs
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact DFunLike.congr_fun (actual_stabilizer_jet_one (E:=E) (G:=H) x) v
  map_mul' a b := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact DFunLike.congr_fun (actual_stabilizer_jet_mul (E:=E) x hs a b) v

theorem actual_native_stabilizer_linearRep_toContinuousLinearMap (a : MulAction.stabilizer H x) :
    (actualNativeStabilizerLinearRep x hs a).toContinuousLinearMap=actualStabilizerNativeJet x a :=
  rfl

theorem actual_native_stabilizer_linearRep_mem_ker_iff (a : MulAction.stabilizer H x) :
    a∈(actualNativeStabilizerLinearRep x hs).ker ↔
      actualStabilizerNativeJet (E:=E) x a=ContinuousLinearMap.id ℝ E := by
  constructor
  · intro h
    exact congrArg ContinuousLinearEquiv.toContinuousLinearMap ((MonoidHom.mem_ker).mp h)
  · intro h
    apply (MonoidHom.mem_ker).mpr
    apply ContinuousLinearEquiv.ext
    funext y
    exact DFunLike.congr_fun h y

variable {x} (C : ActualSeparatedIsotropyLinearization H E x)

include C in
theorem actual_native_stabilizer_kernel_iff_original_germ (a : MulAction.stabilizer H x) :
    a∈(actualNativeStabilizerLinearRep x hs).ker ↔
      (fun y : L=>a.val•y)=ᶠ[𝓝 x](id : L→L) := by
  rw [actual_native_stabilizer_linearRep_mem_ker_iff]
  constructor
  · intro h
    have hx : x∈C.chart.source := by rw [C.source_eq]; exact C.neighborhood.center_mem
    refine Filter.eventuallyEq_of_mem (C.chart.open_source.mem_nhds hx) fun y hy=>?_
    obtain ⟨hY,hC⟩ := C.forwards a y hy
    apply C.chart.toPartialEquiv.injOn hY hy
    rw [hC,h,ContinuousLinearMap.id_apply]
  · intro h
    have hd := h.mfderiv_eq (I:=IE) (I':=IE)
    rw [mfderiv_id] at hd
    exact hd

theorem actual_native_linear_chart_zero_mem :
    (0:E)∈actualIsotropyLinearTarget C := by
  have hx : x∈C.chart.source := by rw [C.source_eq]; exact C.neighborhood.center_mem
  have ht := C.chart.map_source hx
  rw [C.center_zero] at ht
  exact ht

local notation "K" => MulAction.stabilizer H x
local notation "R" => actualNativeStabilizerLinearRep x hs
local notation "Keff" => ActualEffectiveLinearGroup R

theorem actual_native_effective_target_mem (a : Keff) (v : actualIsotropyLinearTarget C) :
    (actualEffectiveLinearRep R a) v.val∈actualIsotropyLinearTarget C := by
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective a
  rw [actual_effective_linear_rep_mk]
  exact (C.backwards k v.val v.property).1

@[reducible]
def actualNativeEffectiveTargetAction : MulAction Keff (actualIsotropyLinearTarget C) where
  smul a v := ⟨actualEffectiveLinearRep R a v.val,actual_native_effective_target_mem hs C a v⟩
  one_smul v := by
    apply Subtype.ext
    change actualEffectiveLinearRep R 1 v.val=v.val
    rw [map_one]
    rfl
  mul_smul a b v := by
    apply Subtype.ext
    change actualEffectiveLinearRep R (a*b) v.val=actualEffectiveLinearRep R a (actualEffectiveLinearRep R b v.val)
    rw [map_mul]
    rfl

theorem actual_native_effective_target_smul_mk (k : K) (v : actualIsotropyLinearTarget C) :
    letI := actualNativeEffectiveTargetAction hs C
    letI := actualIsotropyLinearTargetAction C hs
    (QuotientGroup.mk k : Keff)•v=k•v := by
  letI := actualNativeEffectiveTargetAction hs C
  letI := actualIsotropyLinearTargetAction C hs
  apply Subtype.ext
  exact DFunLike.congr_fun (actual_effective_linear_rep_mk R k) v.val

theorem actual_native_effective_target_faithful :
    letI := actualNativeEffectiveTargetAction hs C
    FaithfulSMul Keff (actualIsotropyLinearTarget C) := by
  letI := actualNativeEffectiveTargetAction hs C
  refine ⟨fun {a b} h=>?_⟩
  apply actual_effective_linear_rep_faithful R
  let f := (actualEffectiveLinearRep R a).toContinuousLinearMap
  let g := (actualEffectiveLinearRep R b).toContinuousLinearMap
  have hG : (f : E→E)=ᶠ[𝓝 (0:E)] (g : E→E) :=
    Filter.eventuallyEq_of_mem ((actualIsotropyLinearTarget C).isOpen.mem_nhds (actual_native_linear_chart_zero_mem C))
      (fun y hy=>congrArg Subtype.val (h ⟨y,hy⟩))
  have hD := hG.fderiv_eq (𝕜:=ℝ)
  rw [f.hasFDerivAt.fderiv,g.hasFDerivAt.fderiv] at hD
  apply ContinuousLinearEquiv.ext
  funext y
  exact DFunLike.congr_fun hD y

#print axioms actualNativeStabilizerLinearRep
#print axioms actual_native_stabilizer_kernel_iff_original_germ
#print axioms actual_native_effective_target_smul_mk
#print axioms actual_native_effective_target_faithful
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
