import CannasHarness.CodexAIGCChapter29NativeHirzebruchCovectorMoment
import CannasHarness.CodexAIGCChapter29NativeHirzebruchFreeness
import CannasHarness.CodexAIGCChapter24NativeRegularDiskAtlas
import Mathlib.Topology.Homeomorph.Quotient

/-! Literal identification of the previous Hirzebruch carrier with
the covector moment level and its actual regular orbit quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

abbrev HirzCovectorLevel (n : ℕ) := NativeMomentLevel (hirzNativeMoment n) (0 : HirzLieDual)
abbrev HirzNativeOrbit (n : ℕ) := nativeLiteralMomentOrbit (hirzNative_isMomentMap n) 0

def hirzLevelNativeHomeomorph (n : ℕ) : HirzLevel n ≃ₜ HirzCovectorLevel n :=
  Homeomorph.setCongr (Set.ext (fun p ↦ (hirzNativeMoment_zero_iff n p).symm))

theorem hirzLevelNativeHomeomorph_val (n : ℕ) (x : HirzLevel n) :
    (hirzLevelNativeHomeomorph n x).val = x.val := rfl

theorem hirzMomentLinear_comp (n : ℕ) (x : HirzAmbient) :
    momentLinear (E := HirzAmbient) (hirzNativeMoment n) x =
      hirzLieCovectorCLM.comp (fderiv ℝ (hirzJointMoment n) x) := by
  let h := hirzJointMoment_hasFDerivAt n x
  have he : HasFDerivAt (hirzNativeMoment n)
      (hirzLieCovectorCLM.comp ((-1/2:ℝ) • hirzConstraintLinear n x)) x :=
    hirzLieCovectorCLM.hasFDerivAt.comp x h
  unfold momentLinear
  rw [mfderiv_eq_fderiv,he.fderiv,h.fderiv]

/-- The exact joint covector value is regular in the previously
proved genuine regular quotient atlas API. -/
theorem hirzNativeMoment_regular (n : ℕ) :
    NativeRegularMomentValue HirzAmbient (hirzNativeMoment n) (0 : HirzLieDual) := by
  intro x
  rw [hirzMomentLinear_comp]
  exact hirzLieCovector_surjective.comp (hirzJointMoment_regular n ((hirzLevelNativeHomeomorph n).symm x))

theorem hirzNativeStabilizer_bot (n : ℕ) (x : HirzCovectorLevel n) :
    (hirzNativeAction n).stabilizer x.val = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  change hirzScale n g x.val = x.val at hg
  exact hirzLevelAction_free n ((hirzLevelNativeHomeomorph n).symm x) g hg

def hirzNativeOrbitRel (n : ℕ) : Setoid (HirzCovectorLevel n) :=
  letI := commMomentLevelAction (hirzNativeAction n) hirzAmbientSymplectic
    (hirzNativeMoment n) (hirzNative_isMomentMap n) 0
  MulAction.orbitRel HirzTorus (HirzCovectorLevel n)

theorem hirzNativeOrbitRel_iff (n : ℕ) (x y : HirzCovectorLevel n) :
    hirzNativeOrbitRel n x y ↔ ∃ g : HirzTorus, hirzScale n g y.val = x.val := by
  letI := commMomentLevelAction (hirzNativeAction n) hirzAmbientSymplectic
    (hirzNativeMoment n) (hirzNative_isMomentMap n) 0
  change MulAction.orbitRel HirzTorus (HirzCovectorLevel n) x y ↔ _
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g,h⟩ ↦ ⟨g,congrArg Subtype.val h⟩,fun ⟨g,h⟩ ↦ ⟨g,Subtype.ext h⟩⟩

/-- No change of underlying orbit semantics or topology: identity
on ambient representatives carries the two literal quotients. -/
def hirzNativeQuotientHomeomorph (n : ℕ) : HirzQuotient n ≃ₜ HirzNativeOrbit n :=
  Homeomorph.Quotient.congr (hirzLevelNativeHomeomorph n) (fun x y ↦ by
    change hirzOrbitRel n x y ↔ hirzNativeOrbitRel n
      (hirzLevelNativeHomeomorph n x) (hirzLevelNativeHomeomorph n y)
    rw [hirzOrbitRel_iff,hirzNativeOrbitRel_iff]
    rfl)

theorem hirzNativeQuotientHomeomorph_class (n : ℕ) (x : HirzLevel n) :
    hirzNativeQuotientHomeomorph n (Quotient.mk (hirzOrbitRel n) x) =
      nativeLiteralMomentClass (hirzNative_isMomentMap n) 0 (hirzLevelNativeHomeomorph n x) := rfl

end CannasHarness.Delzant.Ch29Hirzebruch
