import CannasHarness.Chapter30ActualSliceLevelNativeTangentKernel
import CannasHarness.Chapter30ActualNativeEmbeddedCorestriction
import CannasHarness.Chapter24ActualSmoothQuotientDescent

/-! Cannas §24.4 p.150 b001: the old same-point fixed-level homeomorphism
is smooth in both directions in the independently constructed original
fixed-level and shifted-zero charts, and preserves actual inclusion
pullbacks. No shifted moment-map or quotient construction is repeated. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualShiftedRegularLevelComparison
open Ch30ActualSliceLevelAtlas Ch30NativeChern Ch24ActualSmoothQuotientDescent

variable {E V M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (m : M → V) (c : V)

local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "K" => ActualStandardLevelCoordinates E V
local notation "IK" => 𝓘(ℝ,K)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold IE ∞ M] in
/-- The affine shift is literal subtraction, with no model replacement. -/
def actualMomentTranslateToZero : M → V := fun x ↦ m x - c

local notation "φ" => actualMomentTranslateToZero m c
local notation "P" => ActualNativeFixedLevel m c
local notation "Z" => ActualNativeFixedLevel φ 0
local notation "jP" => (Subtype.val : P → M)
local notation "jZ" => (Subtype.val : Z → M)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold IE ∞ M] in
def actualFixedShiftLevelEquiv : P ≃ Z where
  toFun p := ⟨p.val,sub_eq_zero.mpr p.property⟩
  invFun z := ⟨z.val,sub_eq_zero.mp z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation "u" => actualFixedShiftLevelEquiv m c

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold IE ∞ M] in
theorem actualMomentTranslateToZero_smooth (hm : ContMDiff IE IV ∞ m) : ContMDiff IE IV ∞ φ :=
  hm.sub (show ContMDiff IE IV ∞ (fun _ : M ↦ c) from contMDiff_const)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold IE ∞ M] in
theorem actualMomentTranslateToZero_mfderiv (hm : ContMDiff IE IV ∞ m) (p : M) :
    (mfderiv IE IV φ p : E →L[ℝ] V) = mfderiv IE IV m p := by
  change mfderiv IE IV (m - (fun _ : M ↦ c)) p = _
  have hc : MDifferentiableAt IE IV (fun _ : M ↦ c) p := mdifferentiableAt_const
  rw [mfderiv_sub (hm.mdifferentiableAt (by simp)) hc,mfderiv_const,sub_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold IE ∞ M] in
theorem actual_fixedShiftLevel_regular
    (hm : ContMDiff IE IV ∞ m)
    (hR : ∀ p : P, Surjective (mfderiv IE IV m p.val : E →L[ℝ] V)) (z : Z) :
    Surjective (mfderiv IE IV φ z.val : E →L[ℝ] V) := by
  rw [actualMomentTranslateToZero_mfderiv (E := E) m c hm z.val]
  exact hR ((u).symm z)

@[reducible] def actualOriginalFixedShiftAtlas
    (hm : ContMDiff IE IV ∞ m)
    (hR : ∀ p : P, Surjective (mfderiv IE IV m p.val : E →L[ℝ] V)) : ChartedSpace K P :=
  actualNativeFixedLevelChartedSpace (E := E) m hm c hR (actual_native_fixed_level_standard_finrank (E := E) m c hR)

@[reducible] def actualTranslatedZeroShiftAtlas
    (hm : ContMDiff IE IV ∞ m)
    (hR : ∀ p : P, Surjective (mfderiv IE IV m p.val : E →L[ℝ] V)) : ChartedSpace K Z :=
  let r := actual_fixedShiftLevel_regular (E := E) m c hm hR
  actualNativeFixedLevelChartedSpace (E := E) φ (actualMomentTranslateToZero_smooth (E := E) m c hm) 0 r
    (actual_native_fixed_level_standard_finrank (E := E) φ 0 r)

/-- The literal inverse in the original ambient space is smooth in the
two actual native atlases, not only continuous for the subspace topology. -/
def actualFixedShiftLevelDiffeomorph
    (hm : ContMDiff IE IV ∞ m)
    (hR : ∀ x : P, Surjective (mfderiv IE IV m x.val : E →L[ℝ] V)) :
    letI := actualOriginalFixedShiftAtlas (E := E) m c hm hR
    letI := actualTranslatedZeroShiftAtlas (E := E) m c hm hR
    P ≃ₘ⟮IK,IK⟯ Z := by
  letI := actualOriginalFixedShiftAtlas (E := E) m c hm hR
  letI := actualTranslatedZeroShiftAtlas (E := E) m c hm hR
  let hφ := actualMomentTranslateToZero_smooth (E := E) m c hm
  let rZ := actual_fixedShiftLevel_regular (E := E) m c hm hR
  let dZ := actual_native_fixed_level_standard_finrank (E := E) φ 0 rZ
  let dP := actual_native_fixed_level_standard_finrank (E := E) m c hR
  letI : IsManifold IK ∞ P := actual_native_fixed_level_isManifold (E := E) m hm c hR dP
  letI : IsManifold IK ∞ Z := actual_native_fixed_level_isManifold (E := E) φ hφ 0 rZ dZ
  have hp : ContMDiff IK IE ∞ jP := actual_native_fixed_level_inclusion_smooth (E := E) m hm c hR dP
  have hz : ContMDiff IK IE ∞ jZ := actual_native_fixed_level_inclusion_smooth (E := E) φ hφ 0 rZ dZ
  have ip : ∀ p, Injective (show K →L[ℝ] E from mfderiv IK IE jP p) :=
    fun p ↦ (actual_native_fixed_level_inclusion_jet_range (E := E) m hm c hR dP p).1
  have iz : ∀ z, Injective (show K →L[ℝ] E from mfderiv IK IE jZ z) :=
    fun z ↦ (actual_native_fixed_level_inclusion_jet_range (E := E) φ hφ 0 rZ dZ z).1
  have hrp : range jP ⊆ range jZ := by
    rintro _ ⟨p,rfl⟩
    exact ⟨u p,rfl⟩
  have hrz : range jZ ⊆ range jP := by
    rintro _ ⟨z,rfl⟩
    exact ⟨(u).symm z,rfl⟩
  have ha : ContMDiff IK IK ∞ (u : P → Z) := by
    obtain ⟨a,ha,hra⟩ := book_native_embedded_corestriction jZ hz iz IsEmbedding.subtypeVal jP hp hrp
    have hea : a = (u : P → Z) := funext (fun p ↦ Subtype.ext (hra p))
    exact hea ▸ ha
  have hb : ContMDiff IK IK ∞ ((u).symm : Z → P) := by
    obtain ⟨b,hb,hrb⟩ := book_native_embedded_corestriction jP hp ip IsEmbedding.subtypeVal jZ hz hrz
    have heb : b = ((u).symm : Z → P) := funext (fun z ↦ Subtype.ext (hrb z))
    exact heb ▸ hb
  exact {toEquiv := u,contMDiff_toFun := ha,contMDiff_invFun := hb}

theorem actual_fixedShiftLevelDiffeomorph_inclusions
    (hm : ContMDiff IE IV ∞ m)
    (hR : ∀ x : P, Surjective (mfderiv IE IV m x.val : E →L[ℝ] V)) :
    letI := actualOriginalFixedShiftAtlas (E := E) m c hm hR
    letI := actualTranslatedZeroShiftAtlas (E := E) m c hm hR
    jZ ∘ (actualFixedShiftLevelDiffeomorph (E := E) m c hm hR : P → Z) = jP ∧ jP ∘ ((actualFixedShiftLevelDiffeomorph (E := E) m c hm hR).symm : Z → P) = jZ := ⟨rfl,rfl⟩

theorem actual_fixedShiftLevelDiffeomorph_tangent
    (hm : ContMDiff IE IV ∞ m)
    (hR : ∀ x : P, Surjective (mfderiv IE IV m x.val : E →L[ℝ] V)) (p : P) :
    letI := actualOriginalFixedShiftAtlas (E := E) m c hm hR
    letI := actualTranslatedZeroShiftAtlas (E := E) m c hm hR
    (mfderiv IK IE jZ (actualFixedShiftLevelDiffeomorph (E := E) m c hm hR p) : K →L[ℝ] E).comp ((mfderiv IK IK (actualFixedShiftLevelDiffeomorph (E := E) m c hm hR : P → Z) p : K →L[ℝ] K)) = mfderiv IK IE jP p := by
  letI := actualOriginalFixedShiftAtlas (E := E) m c hm hR
  letI := actualTranslatedZeroShiftAtlas (E := E) m c hm hR
  let hφ := actualMomentTranslateToZero_smooth (E := E) m c hm
  let rZ := actual_fixedShiftLevel_regular (E := E) m c hm hR
  let dZ := actual_native_fixed_level_standard_finrank (E := E) φ 0 rZ
  have hz := actual_native_fixed_level_inclusion_smooth (E := E) φ hφ 0 rZ dZ
  have h := mfderiv_comp p (hz.mdifferentiableAt (by simp)) ((actualFixedShiftLevelDiffeomorph (E := E) m c hm hR).contMDiff.mdifferentiableAt (by simp))
  rw [(actual_fixedShiftLevelDiffeomorph_inclusions (E := E) m c hm hR).1] at h
  exact h.symm

/-- Literal form comparison on the two actual levels, before any
hypotheses or conclusions about the quotient are used. -/
theorem actual_fixedShiftLevelDiffeomorph_pullback
    (hm : ContMDiff IE IV ∞ m)
    (hR : ∀ x : P, Surjective (mfderiv IE IV m x.val : E →L[ℝ] V)) (omega : Form E M 2) :
    letI := actualOriginalFixedShiftAtlas (E := E) m c hm hR
    letI := actualTranslatedZeroShiftAtlas (E := E) m c hm hR
    Form.pullback (E := K) (actualFixedShiftLevelDiffeomorph (E := E) m c hm hR : P → Z) (Form.pullback (E := K) jZ omega) =
      Form.pullback (E := K) jP omega := by
  letI := actualOriginalFixedShiftAtlas (E := E) m c hm hR
  letI := actualTranslatedZeroShiftAtlas (E := E) m c hm hR
  let hφ := actualMomentTranslateToZero_smooth (E := E) m c hm
  let rZ := actual_fixedShiftLevel_regular (E := E) m c hm hR
  let dZ := actual_native_fixed_level_standard_finrank (E := E) φ 0 rZ
  have hz := actual_native_fixed_level_inclusion_smooth (E := E) φ hφ 0 rZ dZ
  rw [← stage_form_pullback_comp (actualFixedShiftLevelDiffeomorph (E := E) m c hm hR : P → Z) jZ (actualFixedShiftLevelDiffeomorph (E := E) m c hm hR).contMDiff hz,
    (actual_fixedShiftLevelDiffeomorph_inclusions (E := E) m c hm hR).1]

#print axioms actualFixedShiftLevelEquiv
#print axioms actualMomentTranslateToZero_mfderiv
#print axioms actual_fixedShiftLevel_regular
#print axioms actualFixedShiftLevelDiffeomorph
#print axioms actual_fixedShiftLevelDiffeomorph_inclusions
#print axioms actual_fixedShiftLevelDiffeomorph_tangent
#print axioms actual_fixedShiftLevelDiffeomorph_pullback
end CannasHarness.Smooth.Ch24ActualShiftedRegularLevelComparison
