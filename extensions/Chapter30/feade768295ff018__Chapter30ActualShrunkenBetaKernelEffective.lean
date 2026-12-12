import CannasHarness.Chapter30ActualInvariantBetaQuotientShrink
import CannasHarness.Chapter30ActualSeparatedIsotropyBochnerChart
import CannasHarness.Chapter30ActualCrossWindowFixedPointJets
import CannasHarness.Chapter30ActualFiniteKernelPushforward

/-! The common ineffective subgroup is the ACTUAL kernel of the
restricted permutations. On a genuine fixed-point Bochner
neighborhood it is precisely the actual native derivative
kernel. The residual quotient acts faithfully and has the same
orbits. The group-order normalization therefore retains one
literal extra divisor for the ineffective kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
noncomputable section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualInvariantBeta
open Ch30ActualCrossWindow Ch30ActualEffectiveLinearModel
open Ch30ActualLevelIsotropyLinearization Ch30FiniteStabilizerChart

section Kernel
variable {K E L : Type*} [Group K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace L] [ChartedSpace E L] [MulAction K L]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_shrunken_kernel_member_iff_fixes
    (U : Opens L) (hU : ∀ (k : K) y,k•y∈U ↔ y∈U) (k : K) :
    letI := actualCrossWindowInvariantOpenAction U hU
    k∈(MulAction.toPermHom K U).ker ↔ ∀ y∈U,k•y=y := by
  letI := actualCrossWindowInvariantOpenAction U hU
  rw [MonoidHom.mem_ker]
  constructor
  · intro e y hy
    exact congrArg Subtype.val (DFunLike.congr_fun e (⟨y,hy⟩ : U))
  · intro e
    apply Equiv.ext
    intro y
    exact Subtype.ext (e y.val y.property)

theorem actual_bochnershrink_kernel_eq_native_jet
    (x : L) (hs : ∀ k : K,ContMDiff IE IE ∞ (fun y : L=>k•y)) (hx : ∀ k : K,k•x=x)
    (C : ActualSeparatedIsotropyLinearization K E x)
    (U : Opens L) (hU : ∀ (k : K) y,k•y∈U ↔ y∈U) (h0 : x∈U)
    (hC : (U:Set L)⊆C.chart.source) :
    letI := actualCrossWindowInvariantOpenAction U hU
    (MulAction.toPermHom K U).ker=actualCrossWindowPointJetKernel x hs hx := by
  letI := actualCrossWindowInvariantOpenAction U hU
  ext k
  rw [actual_shrunken_kernel_member_iff_fixes U hU k,
    mem_actualCrossWindowPointJetKernel x hs hx k]
  constructor
  · intro h
    have he : (fun y : L=>k•y)=ᶠ[𝓝 x](id : L→L) :=
      Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds h0) h
    have hh := he.mfderiv_eq (I:=IE) (I':=IE)
    rw [mfderiv_id] at hh
    exact hh
  · intro hk y hy
    let a : MulAction.stabilizer K x := ⟨k,hx k⟩
    have ha : actualStabilizerNativeJet (E:=E) x a=ContinuousLinearMap.id ℝ E := hk
    obtain ⟨hY,hEq⟩ := C.forwards a y (hC hy)
    apply C.chart.toPartialEquiv.injOn hY (hC hy)
    rw [hEq,ha,ContinuousLinearMap.id_apply]

variable {L₂ Q : Type*} [TopologicalSpace L₂] [TopologicalSpace Q] [MulAction K L₂]

theorem actual_shrunken_common_permutation_kernel
    (f : L→L₂) (hi : Injective f) (hf : ∀ (k : K) x,f (k•x)=k•f x)
    {p₁ : L→Q} {p₂ : L₂→Q} {x : L}
    (S : ActualInvariantBetaQuotientShrink K f p₁ p₂ x) :
    letI := actualCrossWindowInvariantOpenAction S.left S.left_invariant
    letI := actualCrossWindowInvariantOpenAction S.right S.right_invariant
    (MulAction.toPermHom K S.left).ker=(MulAction.toPermHom K S.right).ker := by
  letI := actualCrossWindowInvariantOpenAction S.left S.left_invariant
  letI := actualCrossWindowInvariantOpenAction S.right S.right_invariant
  ext k
  rw [actual_shrunken_kernel_member_iff_fixes S.left S.left_invariant k,
    actual_shrunken_kernel_member_iff_fixes S.right S.right_invariant k]
  constructor
  · intro h y hy
    have hy' : y∈f '' (S.left:Set L) := S.exact_lift_image ▸ hy
    obtain ⟨z,hz,rfl⟩ := hy'
    exact (hf k z).symm.trans (congrArg f (h z hz))
  · intro h z hz
    apply hi
    have hF : f z∈S.right := by
      change f z∈(S.right:Set L₂)
      rw [S.exact_lift_image]
      exact ⟨z,hz,rfl⟩
    exact (hf k z).trans (h (f z) hF)
end Kernel

section Effective
variable (K Z : Type*) [Group K] [MulAction K Z]

abbrev ActualShrunkenEffectiveGroup := K ⧸ (MulAction.toPermHom K Z).ker

@[reducible]
def actualShrunkenEffectiveAction : MulAction (ActualShrunkenEffectiveGroup K Z) Z :=
  MulAction.compHom Z (QuotientGroup.kerLift (MulAction.toPermHom K Z))

theorem actual_shrunken_effective_mk (k : K) (z : Z) :
    letI := actualShrunkenEffectiveAction K Z
    (QuotientGroup.mk k : ActualShrunkenEffectiveGroup K Z)•z=k•z :=
  DFunLike.congr_fun (QuotientGroup.kerLift_mk (MulAction.toPermHom K Z) k) z

theorem actual_shrunken_effective_faithful :
    letI := actualShrunkenEffectiveAction K Z
    FaithfulSMul (ActualShrunkenEffectiveGroup K Z) Z := by
  letI := actualShrunkenEffectiveAction K Z
  refine ⟨fun {a b} h=>?_⟩
  apply QuotientGroup.kerLift_injective (MulAction.toPermHom K Z)
  exact Equiv.ext h

theorem actual_shrunken_effective_orbits (u v : Z) :
    letI := actualShrunkenEffectiveAction K Z
    u∈MulAction.orbit (ActualShrunkenEffectiveGroup K Z) v ↔ u∈MulAction.orbit K v := by
  letI := actualShrunkenEffectiveAction K Z
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨k,(actual_shrunken_effective_mk K Z k v).symm.trans ha⟩
  · rintro ⟨k,hk⟩
    exact ⟨QuotientGroup.mk k,(actual_shrunken_effective_mk K Z k v).trans hk⟩

theorem actual_shrunken_effective_cardinal :
    Nat.card K=Nat.card (ActualShrunkenEffectiveGroup K Z)*Nat.card (MulAction.toPermHom K Z).ker :=
  Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.toPermHom K Z).ker

variable {Q : Type*} [MeasurableSpace Z] [MeasurableSpace Q]

theorem actual_shrunken_effective_normalization (p : Z→Q) (σ : Measure Z) :
    actualFiniteChartPushforward K p σ =
      (Nat.card (MulAction.toPermHom K Z).ker : ℝ≥0∞)⁻¹ •
        actualFiniteChartPushforward (ActualShrunkenEffectiveGroup K Z) p σ := by
  unfold actualFiniteChartPushforward
  rw [smul_smul,actual_shrunken_effective_cardinal K Z,Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),mul_comm]
end Effective

#print axioms actual_shrunken_kernel_member_iff_fixes
#print axioms actual_bochnershrink_kernel_eq_native_jet
#print axioms actual_shrunken_common_permutation_kernel
#print axioms actual_shrunken_effective_mk
#print axioms actual_shrunken_effective_faithful
#print axioms actual_shrunken_effective_orbits
#print axioms actual_shrunken_effective_cardinal
#print axioms actual_shrunken_effective_normalization
end CannasHarness.Smooth.Ch30ActualInvariantBeta
