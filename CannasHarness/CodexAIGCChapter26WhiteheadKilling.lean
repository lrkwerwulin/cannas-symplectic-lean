import CannasHarness.CodexAIGCChapter26PerfectH1
import Mathlib.LinearAlgebra.Trace

/-! §26.3 PDF175:b003: the algebraic cocycle argument behind Whitehead's
second lemma. The nondegeneracy of the Killing form is a separate input. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26CEH1

section Algebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The linear operator obtained by raising the first slot of a two-cochain. -/
def cocycleRaise (B c : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate) : L →ₗ[ℝ] L :=
  (B.toDual hB).symm.toLinearMap.comp c

theorem cocycleRaise_apply (B c : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate)
    (x y : L) : B (cocycleRaise B c hB x) y = c x y :=
  LinearMap.BilinForm.symmCompOfNondegenerate_left_apply c hB y x

/-- A genuine alternating two-cocycle raises to a derivation with respect
to a symmetric invariant nondegenerate form, with no innerness assumption. -/
theorem cocycleRaise_derivation (B c : LinearMap.BilinForm ℝ L)
    (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hi : ∀ x y z : L, B ⁅x,y⁆ z = B x ⁅y,z⁆)
    (hc : c.IsAlt)
    (hz : ∀ x y z : L, c ⁅x,y⁆ z + c ⁅y,z⁆ x + c ⁅z,x⁆ y = 0)
    (x y : L) :
    cocycleRaise B c hB ⁅x,y⁆ =
      ⁅cocycleRaise B c hB x,y⁆ + ⁅x,cocycleRaise B c hB y⁆ := by
  let T := cocycleRaise B c hB
  apply (B.toDual hB).injective
  ext z
  change B (T ⁅x,y⁆) z = B (⁅T x,y⁆ + ⁅x,T y⁆) z
  have ha := DFunLike.congr_fun (B.map_add (⁅T x,y⁆) (⁅x,T y⁆)) z
  change B (⁅T x,y⁆ + ⁅x,T y⁆) z = B ⁅T x,y⁆ z + B ⁅x,T y⁆ z at ha
  rw [ha,hi (T x) y z]
  have hcyc : B ⁅x,T y⁆ z = B (T y) ⁅z,x⁆ := by
    calc
      B ⁅x,T y⁆ z = B x ⁅T y,z⁆ := hi x (T y) z
      _ = B ⁅T y,z⁆ x := hs.eq _ _
      _ = B (T y) ⁅z,x⁆ := hi (T y) z x
  have hp : B (T ⁅x,y⁆) z = c ⁅x,y⁆ z := cocycleRaise_apply B c hB _ _
  have hpx : B (T x) ⁅y,z⁆ = c x ⁅y,z⁆ := cocycleRaise_apply B c hB _ _
  have hpy : B (T y) ⁅z,x⁆ = c y ⁅z,x⁆ := cocycleRaise_apply B c hB _ _
  rw [hp,hpx,hcyc,hpy,← hc.neg_eq ⁅y,z⁆ x,← hc.neg_eq ⁅z,x⁆ y]
  linarith [hz x y z]


#print axioms cocycleRaise_apply
#print axioms cocycleRaise_derivation

/-- The adjoint endomorphism, acting by the actual bracket. -/
def whiteheadAd (x : L) : L →ₗ[ℝ] L where
  toFun y := ⁅x,y⁆
  map_add' y z := lie_add x y z
  map_smul' r y := LieAlgebra.lie_smul r x y

omit [FiniteDimensional ℝ L] in
private theorem ad_add (x y : L) : whiteheadAd (x+y) = whiteheadAd x + whiteheadAd y :=
  LinearMap.ext fun z => add_lie x y z

omit [FiniteDimensional ℝ L] in
private theorem ad_smul (r : ℝ) (x : L) : whiteheadAd (r • x) = r • whiteheadAd x :=
  LinearMap.ext fun z => smul_lie r x z

omit [FiniteDimensional ℝ L] in
private theorem ad_bracket (x y : L) :
    whiteheadAd ⁅x,y⁆ = whiteheadAd x * whiteheadAd y - whiteheadAd y * whiteheadAd x := by
  apply LinearMap.ext
  intro z
  change ⁅⁅x,y⁆,z⁆ = ⁅x,⁅y,z⁆⁆ - ⁅y,⁅x,z⁆⁆
  exact lie_lie x y z

/-- Trace pairing for actual adjoint operators, the defining Killing formula.
This construction keeps the assertion independent of heavier root-space APIs. -/
def whiteheadTraceKilling : LinearMap.BilinForm ℝ L where
  toFun x :=
    { toFun y := LinearMap.trace ℝ L (whiteheadAd x * whiteheadAd y)
      map_add' y z := by
        rw [ad_add,mul_add,map_add]
      map_smul' r y := by
        rw [ad_smul,mul_smul_comm,map_smul]
        rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change LinearMap.trace ℝ L (whiteheadAd (x+y) * whiteheadAd z) =
      LinearMap.trace ℝ L (whiteheadAd x * whiteheadAd z) +
        LinearMap.trace ℝ L (whiteheadAd y * whiteheadAd z)
    rw [ad_add,add_mul,map_add]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    change LinearMap.trace ℝ L (whiteheadAd (r • x) * whiteheadAd y) =
      r • LinearMap.trace ℝ L (whiteheadAd x * whiteheadAd y)
    rw [ad_smul,smul_mul_assoc,map_smul]

omit [FiniteDimensional ℝ L] in
private theorem killing_symm : (whiteheadTraceKilling (L := L)).IsSymm := by
  constructor
  intro x y
  exact LinearMap.trace_mul_comm ℝ (whiteheadAd x) (whiteheadAd y)

omit [FiniteDimensional ℝ L] in
private theorem killing_invariant (x y z : L) :
    whiteheadTraceKilling ⁅x,y⁆ z = whiteheadTraceKilling x ⁅y,z⁆ := by
  change LinearMap.trace ℝ L (whiteheadAd ⁅x,y⁆ * whiteheadAd z) =
    LinearMap.trace ℝ L (whiteheadAd x * whiteheadAd ⁅y,z⁆)
  rw [ad_bracket,ad_bracket]
  exact LinearMap.trace_lie_mul_eq (whiteheadAd x) (whiteheadAd y) (whiteheadAd z)

private def adTraceCovector (T : L →ₗ[ℝ] L) : Module.Dual ℝ L where
  toFun x := LinearMap.trace ℝ L (T * whiteheadAd x)
  map_add' x y := by rw [ad_add,mul_add,map_add]
  map_smul' r x := by
    rw [ad_smul,mul_smul_comm,map_smul]
    rfl

/-- In the actual trace Killing form, a linear Lie derivation is inner.
This is the short trace proof, without depending on the heavier pinned
Killing/root-space development. -/
theorem whiteheadTrace_derivation_inner
    (hK : (whiteheadTraceKilling (L := L)).Nondegenerate) (T : L →ₗ[ℝ] L)
    (hT : ∀ x y, T ⁅x,y⁆ = ⁅T x,y⁆ + ⁅x,T y⁆) :
    ∃ z : L, T = whiteheadAd z := by
  let K : LinearMap.BilinForm ℝ L := whiteheadTraceKilling
  let z : L := (K.toDual hK).symm (adTraceCovector T)
  have hz (x : L) : K z x = adTraceCovector T x :=
    DFunLike.congr_fun ((K.toDual hK).apply_symm_apply (adTraceCovector T)) x
  have hc (x : L) : T * whiteheadAd x - whiteheadAd x * T = whiteheadAd (T x) := by
    apply LinearMap.ext
    intro y
    change T ⁅x,y⁆ - ⁅x,T y⁆ = ⁅T x,y⁆
    rw [hT]
    abel
  refine ⟨z, ?_⟩
  apply LinearMap.ext
  intro x
  apply (K.toDual hK).injective
  apply LinearMap.ext
  intro y
  change K (T x) y = K ⁅z,x⁆ y
  rw [killing_invariant, hz]
  change LinearMap.trace ℝ L (whiteheadAd (T x) * whiteheadAd y) =
    LinearMap.trace ℝ L (T * whiteheadAd ⁅x,y⁆)
  rw [← hc x,ad_bracket]
  exact LinearMap.trace_lie_mul_eq T (whiteheadAd x) (whiteheadAd y)

/-- The genuine coboundary formula with the minus sign of the textbook
differential, assuming the actual trace Killing form is nondegenerate. -/
theorem whiteheadTrace_cocycle_exact
    (hK : (whiteheadTraceKilling (L := L)).Nondegenerate)
    (c : LinearMap.BilinForm ℝ L) (hc : c.IsAlt)
    (hz : ∀ x y z : L, c ⁅x,y⁆ z + c ⁅y,z⁆ x + c ⁅z,x⁆ y = 0) :
    ∃ β : Module.Dual ℝ L, ∀ x y, c x y = -β ⁅x,y⁆ := by
  let K : LinearMap.BilinForm ℝ L := whiteheadTraceKilling
  let T := cocycleRaise K c hK
  have ht : ∀ x y, T ⁅x,y⁆ = ⁅T x,y⁆ + ⁅x,T y⁆ :=
    cocycleRaise_derivation K c hK killing_symm killing_invariant hc hz
  obtain ⟨z,hz⟩ := whiteheadTrace_derivation_inner hK T ht
  refine ⟨-K z, fun x y => ?_⟩
  have hx := cocycleRaise_apply K c hK x y
  change K (T x) y = c x y at hx
  rw [hz] at hx
  change K ⁅z,x⁆ y = c x y at hx
  rw [killing_invariant] at hx
  change c x y = -(-K z ⁅x,y⁆)
  rw [neg_neg, hx]

end Algebra

#print axioms whiteheadTraceKilling
#print axioms whiteheadTrace_derivation_inner
#print axioms whiteheadTrace_cocycle_exact

section Native
variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local instance ch26WhiteheadLieGroup3 : LieGroup ID (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := (∞ : WithTop ℕ∞)) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)

/-- The actual tangent Killing form, using the literal left-invariant
bracket identified with Mathlib in the preceding CE development. -/
def nativeTangentTraceKilling : LinearMap.BilinForm ℝ D :=
  whiteheadTraceKilling (L := GroupLieAlgebra ID G)

/-- The original H² vanishing claim under genuine tangent Killing
nondegeneracy, with no compact-perfect ⇒ nondegenerate step assumed. -/
theorem lieH2Vanishes_of_nativeKilling_nondegenerate
    (hK : (nativeTangentTraceKilling (D := D) (G := G)).Nondegenerate) :
    LieH2Vanishes (D := D) (G := G) := by
  intro c hc hz
  change (whiteheadTraceKilling (L := GroupLieAlgebra ID G)).Nondegenerate at hK
  letI ch26WhiteheadNativeFinite : FiniteDimensional ℝ (GroupLieAlgebra ID G) :=
    ‹FiniteDimensional ℝ D›
  exact whiteheadTrace_cocycle_exact (L := GroupLieAlgebra ID G) hK c hc hz

#print axioms nativeTangentTraceKilling
#print axioms lieH2Vanishes_of_nativeKilling_nondegenerate
end Native
end CannasHarness.Smooth.Ch26CEH1
