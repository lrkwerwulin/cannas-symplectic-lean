import CannasHarness.Chapter27ClosedAdditiveSubgroupActualLine
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

noncomputable section
open Set Function Topology

namespace CannasHarness.Smooth.Ch27ClosedLiftLattice
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The genuine full-line space of a closed subgroup is closed: it is
the intersection of the actual scalar inverse images of the subgroup. -/
theorem actual_full_line_space_closed (A : AddSubgroup V) (hA : IsClosed (A : Set V)) :
    IsClosed (fullRealLineSpace A : Set V) := by
  have hEq : (fullRealLineSpace A : Set V) =
      ⋂ t : ℝ, (fun v : V => t • v) ⁻¹' (A : Set V) := by
    ext v
    simp
  rw [hEq]
  exact isClosed_iInter (fun t => hA.preimage (continuous_const.smul continuous_id))

/-- The actual image subgroup in the ordinary real vector quotient by
the genuine line space. No arbitrary coordinate complement is chosen. -/
def quotientFullLineImage (A : AddSubgroup V) :
    AddSubgroup (V ⧸ fullRealLineSpace A) :=
  A.map (fullRealLineSpace A).mkQ.toAddMonoidHom

/-- Saturation holds exactly because every point of the line space
already belongs to the original subgroup. -/
theorem actual_full_line_quotient_image_preimage (A : AddSubgroup V) :
    (fullRealLineSpace A).mkQ ⁻¹' (quotientFullLineImage A : Set (V ⧸ fullRealLineSpace A)) =
      (A : Set V) := by
  ext x
  let W := fullRealLineSpace A
  change W.mkQ x∈A.map W.mkQ.toAddMonoidHom ↔ x∈A
  constructor
  · rintro ⟨y,hy,hyx⟩
    change W.mkQ y=W.mkQ x at hyx
    have hd : x-y∈W := (Submodule.Quotient.mk_eq_zero W).mp (show W.mkQ (x-y)=0 by
      rw [map_sub,hyx,sub_self])
    have hda : x-y∈A := full_real_line_space_subset A hd
    simpa only [sub_add_cancel] using A.add_mem hda hy
  · intro hx
    exact ⟨x,hx,rfl⟩

variable [FiniteDimensional ℝ V]

/-- The original quotient subgroup is both closed and discrete. If a
whole real line existed in the quotient image, EVERY real multiple
of an actual chosen lift would be in the original subgroup by exact
saturation, hence the quotient line would be zero. -/
theorem actual_full_line_quotient_closed_discrete (A : AddSubgroup V)
    (hA : IsClosed (A : Set V)) :
    IsClosed (quotientFullLineImage A : Set (V ⧸ fullRealLineSpace A)) ∧
      DiscreteTopology (quotientFullLineImage A) := by
  let W := fullRealLineSpace A
  letI : IsClosed (W : Set V) := actual_full_line_space_closed A hA
  let B := quotientFullLineImage A
  have hPre : W.mkQ ⁻¹' (B : Set (V ⧸ W)) = (A : Set V) :=
    actual_full_line_quotient_image_preimage A
  have hB : IsClosed (B : Set (V ⧸ W)) :=
    W.isQuotientMap_mkQ.isCoinducing.isClosed_preimage.mp (hPre.symm ▸ hA)
  refine ⟨hB,closed_subgroup_discrete_of_zero_line_space B hB ?_⟩
  apply le_antisymm _ bot_le
  intro q hq
  obtain ⟨v,rfl⟩ := W.mkQ_surjective q
  have hv : v∈W := by
    intro t
    have ht : W.mkQ (t • v)∈B := by
      rw [map_smul]
      exact hq t
    change t • v∈W.mkQ ⁻¹' (B : Set (V ⧸ W)) at ht
    rwa [hPre] at ht
  have hQ : W.mkQ v=0 := (Submodule.Quotient.mk_eq_zero W).mpr hv
  exact hQ.symm ▸ (Submodule.zero_mem (⊥ : Submodule ℝ (V ⧸ W)))

#print axioms actual_full_line_space_closed
#print axioms actual_full_line_quotient_image_preimage
#print axioms actual_full_line_quotient_closed_discrete
end CannasHarness.Smooth.Ch27ClosedLiftLattice
