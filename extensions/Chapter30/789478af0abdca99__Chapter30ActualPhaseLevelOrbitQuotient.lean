import CannasHarness.Chapter30ActualFreePhaseProductAction
import Mathlib.Topology.Constructions
import Mathlib.GroupTheory.GroupAction.Defs

/-! Exact level and orbit quotient of an actual factored phase moment.
The source is the subtype of the *literal* upstairs level, with its
inherited topology and actual restricted left action. The orbit quotient
is the stock topological quotient of that action, not an assigned type. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch30ActualFreePhaseReduction

variable {G X Y : Type*} [Group G]
variable (f : G×X→Y) (m : X→Y)
  (hF : f=m∘(Prod.snd : G×X→X)) (z : Y)

abbrev ActualPhaseMomentLevel := {p : G×X // f p=z}
abbrev ActualSliceMomentLevel := {x : X // m x=z}

include hF in
omit [Group G] in
theorem actual_phase_moment_level_characterization (p : G×X) :
    f p=z ↔ m p.2=z := by
  rw [hF]
  rfl

/-- Restrict the *same* left phase multiplication to the literal
upstairs level, using actual invariance from its factorization. -/
@[reducible]
def actualPhaseLevelMulAction : MulAction G (ActualPhaseMomentLevel f z) where
  smul a p := ⟨actualPhaseLeft a p.val,
    (actual_phase_moment_level_characterization f m hF z (actualPhaseLeft a p.val)).2
      ((actual_phase_moment_level_characterization f m hF z p.val).1 p.property)⟩
  one_smul p := Subtype.ext (Prod.ext (one_mul p.val.1) rfl)
  mul_smul a b p := Subtype.ext (Prod.ext (mul_assoc a b p.val.1) rfl)

abbrev ActualPhaseLevelOrbitQuotient :=
  Quotient (@MulAction.orbitRel G (ActualPhaseMomentLevel f z) _ (actualPhaseLevelMulAction f m hF z))

def actualPhaseLevelToSlice (p : ActualPhaseMomentLevel f z) : ActualSliceMomentLevel m z :=
  ⟨p.val.2,(actual_phase_moment_level_characterization f m hF z _).1 p.property⟩

def actualPhaseSliceLevelSection (x : ActualSliceMomentLevel m z) : ActualPhaseMomentLevel f z :=
  ⟨((1:G),x.val),(actual_phase_moment_level_characterization f m hF z _).2 x.property⟩

theorem actual_phase_level_left_is_free (a : G) (p : ActualPhaseMomentLevel f z) :
    letI := actualPhaseLevelMulAction f m hF z
    a•p=p ↔ a=1 := by
  letI := actualPhaseLevelMulAction f m hF z
  exact ⟨fun h=>(actual_phase_left_fix_iff a p.val).1 (congrArg Subtype.val h),
    fun h=>Subtype.ext ((actual_phase_left_fix_iff a p.val).2 h)⟩

theorem actual_phase_level_projection_orbit_fibers (p q : ActualPhaseMomentLevel f z) :
    letI := actualPhaseLevelMulAction f m hF z
    actualPhaseLevelToSlice f m hF z p=actualPhaseLevelToSlice f m hF z q ↔
      MulAction.orbitRel G (ActualPhaseMomentLevel f z) p q := by
  letI := actualPhaseLevelMulAction f m hF z
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (actual_phase_left_orbit_iff p.val q.val).2 (congrArg Subtype.val h)
    exact ⟨a,Subtype.ext ha⟩
  · rintro ⟨a,ha⟩
    exact Subtype.ext ((actual_phase_left_orbit_iff p.val q.val).1 ⟨a,congrArg Subtype.val ha⟩)

variable [TopologicalSpace G] [TopologicalSpace X]

omit [Group G] in
theorem actual_phase_level_projection_continuous :
    Continuous (actualPhaseLevelToSlice f m hF z) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk _

theorem actual_phase_slice_section_continuous :
    Continuous (actualPhaseSliceLevelSection f m hF z) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- Actual product homeomorphism of the literal Hamiltonian level,
with inherited topologies (including empty levels). -/
def actualPhaseMomentLevelHomeomorph :
    ActualPhaseMomentLevel f z ≃ₜ G×ActualSliceMomentLevel m z where
  toFun p := (p.val.1,actualPhaseLevelToSlice f m hF z p)
  invFun p := ⟨(p.1,p.2.val),(actual_phase_moment_level_characterization f m hF z _).2 p.2.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext rfl (Subtype.ext rfl)
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (actual_phase_level_projection_continuous f m hF z)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Genuine stock orbit quotient topology, identified by the
projection to the second coordinate and the unit-phase representative. -/
def actualPhaseLevelOrbitQuotientHomeomorph :
    ActualPhaseLevelOrbitQuotient f m hF z ≃ₜ ActualSliceMomentLevel m z := by
  letI := actualPhaseLevelMulAction f m hF z
  let r := MulAction.orbitRel G (ActualPhaseMomentLevel f z)
  let π := actualPhaseLevelToSlice f m hF z
  let s := actualPhaseSliceLevelSection f m hF z
  have hR (p q : ActualPhaseMomentLevel f z) (h : r p q) : π p=π q :=
    (actual_phase_level_projection_orbit_fibers f m hF z p q).2 h
  refine { toFun := @Quotient.lift _ _ r π hR
           invFun := fun u=>@Quotient.mk' _ r (s u)
           left_inv := ?_
           right_inv := fun _=>Subtype.ext rfl
           continuous_toFun := (actual_phase_level_projection_continuous f m hF z).quotient_lift hR
           continuous_invFun := continuous_quotient_mk'.comp (actual_phase_slice_section_continuous f m hF z) }
  intro u
  refine Quotient.inductionOn' u (fun p=>?_ )
  apply Quotient.sound
  exact (actual_phase_level_projection_orbit_fibers f m hF z (s (π p)) p).1 (Subtype.ext rfl)

theorem actual_phase_level_quotient_homeomorph_on_point (p : ActualPhaseMomentLevel f z) :
    letI := actualPhaseLevelMulAction f m hF z
    letI : Setoid (ActualPhaseMomentLevel f z) := MulAction.orbitRel G _
    actualPhaseLevelOrbitQuotientHomeomorph f m hF z
      (Quotient.mk' p : ActualPhaseLevelOrbitQuotient f m hF z)=
      actualPhaseLevelToSlice f m hF z p := rfl

#print axioms actual_phase_moment_level_characterization
#print axioms actualPhaseLevelMulAction
#print axioms actual_phase_level_left_is_free
#print axioms actual_phase_level_projection_orbit_fibers
#print axioms actualPhaseMomentLevelHomeomorph
#print axioms actualPhaseLevelOrbitQuotientHomeomorph
#print axioms actual_phase_level_quotient_homeomorph_on_point
end CannasHarness.Smooth.Ch30ActualFreePhaseReduction
