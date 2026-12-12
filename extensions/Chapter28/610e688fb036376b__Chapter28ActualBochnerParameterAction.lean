import CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBochnerParameterAction
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice

variable {D E G M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M) (p : M) (hp : ∀ h : G,ψ.action h p=p)
variable (W : Submodule ℝ E)(c : OpenPartialHomeomorph M E)
local notation "X" => actualBochnerSliceOpen W c
local notation "s" => actualBochnerSliceMap W c
local notation "ρ" => fixedTangentRepresentation ψ p hp

/-- Actual Bochner compatibility: the native tangent representation
preserves the literal open slice and realizes the true original action. -/
def ActualBochnerParameterCompatible : Prop :=
  ∀ (h : G)(u : X),∃ v : X,v.val.val=ρ h u.val.val ∧ s v=ψ.action h (s u)

variable (hC : ActualBochnerParameterCompatible ψ p hp W c)

/-- Restrict the actual full stabilizer to the true Bochner parameter
set. No action law or independent linear representation is supplied. -/
@[implicit_reducible] def actualBochnerParameterMulAction : MulAction G X where
  smul g u := Classical.choose (hC g u)
  one_smul u := actualBochnerSliceMap_injective W c
    ((Classical.choose_spec (hC 1 u)).2.trans (ψ.one (s u)))
  mul_smul g h u := actualBochnerSliceMap_injective W c (by
    change s (Classical.choose (hC (g*h) u))=s (Classical.choose (hC g (Classical.choose (hC h u))))
    exact (Classical.choose_spec (hC (g*h) u)).2.trans ((ψ.mul g h (s u)).trans
      ((congrArg (ψ.action g) (Classical.choose_spec (hC h u)).2).symm.trans
        (Classical.choose_spec (hC g (Classical.choose (hC h u)))).2.symm)))

theorem actualBochnerParameter_coordinates (g : G) (u : X) :
    letI := actualBochnerParameterMulAction ψ p hp W c hC
    (g•u : X).val.val=ρ g u.val.val :=
  (Classical.choose_spec (hC g u)).1

theorem actualBochnerParameter_slice_equivariant (g : G) (u : X) :
    letI := actualBochnerParameterMulAction ψ p hp W c hC
    s (g•u)=ψ.action g (s u) :=
  (Classical.choose_spec (hC g u)).2

theorem actualBochnerParameter_center_fixed (z : X) (hz : s z=p) (g : G) :
    letI := actualBochnerParameterMulAction ψ p hp W c hC
    g•z=z := by
  letI := actualBochnerParameterMulAction ψ p hp W c hC
  apply actualBochnerSliceMap_injective W c
  exact (actualBochnerParameter_slice_equivariant ψ p hp W c hC g z).trans
    ((congrArg (ψ.action g) hz).trans ((hp g).trans hz.symm))

variable [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The actual inherited slice action is jointly continuous, from
the original smooth native derivative representation and both actual
subtype topologies. This is more than separately continuous action. -/
theorem actualBochnerParameter_joint_continuous :
    letI := actualBochnerParameterMulAction ψ p hp W c hC
    Continuous (fun q : G×X↦q.1•q.2) := by
  letI := actualBochnerParameterMulAction ψ p hp W c hC
  let v (q : G×X) : E := ρ q.1 q.2.val.val
  have hv : Continuous v := by
    have hρ : Continuous (fun g : G↦(ρ g).toContinuousLinearMap) :=
      (fixedTangentRepresentation_contMDiff ψ p hp).continuous
    exact (hρ.comp continuous_fst).clm_apply
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have he (q : G×X) : (q.1•q.2 : X).val.val=v q :=
    actualBochnerParameter_coordinates ψ p hp W c hC q.1 q.2
  let w (q : G×X) : W :=
    ⟨v q,(congrArg (fun y : E↦y∈W) (he q)).mp (q.1•q.2 : X).val.property⟩
  have hw : Continuous w := hv.subtype_mk _
  let Z (q : G×X) : X :=
    ⟨w q,(congrArg (fun y : E↦y∈c.target) (he q)).mp (q.1•q.2 : X).property⟩
  have hZ : Continuous Z := hw.subtype_mk _
  have eq₀ : (fun q : G×X↦q.1•q.2)=Z :=
    funext fun q↦Subtype.ext (Subtype.ext (he q))
  rwa [eq₀]

end CannasHarness.Chapter28ActualBochnerParameterAction
