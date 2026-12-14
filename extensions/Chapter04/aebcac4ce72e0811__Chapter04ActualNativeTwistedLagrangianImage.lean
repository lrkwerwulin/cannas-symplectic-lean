import CannasHarness.Chapter04ActualNativeEmbeddedRangeChart
import CannasHarness.Chapter04ActualNativeCotangentProductTwist

/-! The literal embedded image Y^σ from original §4.1. Its atlas lives
on the actual subtype of the original product of cotangent manifolds.
The tangent image is computed by chain rules for the genuine inclusion
and the genuine second-factor reflection. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct
open Ch04NativeEmbeddedRange CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E F D X Y N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [TopologicalSpace N] [ChartedSpace D N]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "I" => ModelWithCorners.prod IX IY
local notation "ID" => 𝓘(ℝ,D)
local notation "P" => (TX × TY)
local notation "S" => (nativeCotangentProductTwist : P ≃ₘ⟮I,I⟯ P)

/-- The native tangent image equals its symplectic annihilator, read
in each genuine, marked factor chart at the given actual point. -/
def nativeMarkedLagrangian
    (Ω : X → Y → (z : P) → TangentSpace I z → TangentSpace I z → ℝ) (i : N → P) : Prop :=
  ∀ x (a : X) (b : Y), (i x).1.proj ∈ (chartAt E a).source →
    (i x).2.proj ∈ (chartAt F b).source →
    ∀ u : TangentSpace I (i x),
      u ∈ Set.range (mfderiv ID I i x) ↔
        ∀ v ∈ Set.range (mfderiv ID I i x), Ω a b (i x) u v = 0

def nativeTwistedEmbedding (i : N → P) : N → P := S ∘ i

theorem nativeTwistedEmbedding_isEmbedding {i : N → P} (hi : IsEmbedding i) :
    IsEmbedding (nativeTwistedEmbedding i) :=
  (Diffeomorph.toHomeomorph S).isEmbedding.comp hi

theorem nativeTwistedEmbedding_contMDiff {i : N → P} (hi : ContMDiff ID I ∞ i) :
    ContMDiff ID I ∞ (nativeTwistedEmbedding i) :=
  (Diffeomorph.contMDiff S).comp hi

omit [TopologicalSpace N] in
theorem nativeTwistedEmbedding_range (i : N → P) :
    Set.range (nativeTwistedEmbedding i) = S '' Set.range i :=
  Set.range_comp S i

theorem nativeTwistedEmbedding_jet {i : N → P} (hi : ContMDiff ID I ∞ i)
    (x : N) (u : TangentSpace ID x) :
    mfderiv ID I (nativeTwistedEmbedding i) x u =
      mfderiv I I S (i x) (mfderiv ID I i x u) :=
  mfderiv_comp_apply x (((Diffeomorph.contMDiff S) (i x)).mdifferentiableAt (by simp))
    ((hi x).mdifferentiableAt (by simp)) u

theorem nativeTwistedEmbedding_jet_injective {i : N → P} (hi : ContMDiff ID I ∞ i)
    (hinj : ∀ x, Injective (mfderiv ID I i x)) (x : N) :
    Injective (mfderiv ID I (nativeTwistedEmbedding i) x) := by
  intro u v h
  rw [nativeTwistedEmbedding_jet hi, nativeTwistedEmbedding_jet hi] at h
  have he := congrArg (fun w : CPhase E × CPhase F => mfderiv I I (Diffeomorph.symm S) (S (i x)) w) h
  rw [native_diffeo_jet_left, native_diffeo_jet_left] at he
  exact hinj x he

theorem nativeTwistedEmbedding_lagrangian {i : N → P} (hi : ContMDiff ID I ∞ i)
    (hY : nativeMarkedLagrangian (D := D) cotOriginalProductSum i) :
    nativeMarkedLagrangian (D := D) cotOriginalProductDifference (nativeTwistedEmbedding i) := by
  intro x a b ha hb w
  let D₀ := mfderiv ID I i x
  let D₁ := mfderiv ID I (nativeTwistedEmbedding i) x
  let L := mfderiv I I S (i x)
  let K := mfderiv I I (Diffeomorph.symm S) (S (i x))
  have hLinj : Injective L := fun u v huv =>
    (native_diffeo_jet_left S (i x) u).symm.trans
      ((congrArg (fun t : CPhase E × CPhase F => K t) huv).trans (native_diffeo_jet_left S (i x) v))
  have hLsurj : Surjective L := fun v => ⟨K v,native_diffeo_jet_right S (i x) v⟩
  have hD (u : D) : D₁ u = L (D₀ u) := nativeTwistedEmbedding_jet hi x u
  have hmem (v : CPhase E × CPhase F) : L v ∈ Set.range D₁ ↔ v ∈ Set.range D₀ := by
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u,hLinj ((hD u).symm.trans hu)⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u,hD u⟩
  have hPair (u v : CPhase E × CPhase F) :
      cotOriginalProductDifference a b (S (i x)) (L u) (L v) =
        cotOriginalProductSum a b (i x) u v :=
    nativeCotangentProductTwist_chart_signed a b (i x) hb u v
  obtain ⟨w₀,rfl⟩ := hLsurj w
  change L w₀ ∈ Set.range D₁ ↔
    ∀ v ∈ Set.range D₁, cotOriginalProductDifference a b (S (i x)) (L w₀) v = 0
  rw [hmem]
  constructor
  · intro hw v hv
    obtain ⟨v₀,rfl⟩ := hLsurj v
    rw [hPair]
    exact (hY x a b ha hb w₀).1 hw v₀ ((hmem v₀).1 hv)
  · intro hw
    apply (hY x a b ha hb w₀).2
    intro v hv
    rw [← hPair]
    exact hw (L v) ((hmem v).2 hv)

abbrev NativeTwistedImage (i : N → P) := Set.range (nativeTwistedEmbedding i)

@[implicit_reducible]
def nativeTwistedImageChart {i : N → P} (hi : IsEmbedding i) : ChartedSpace D (NativeTwistedImage i) :=
  rangeChart (D := D) (nativeTwistedEmbedding_isEmbedding hi)

theorem nativeTwistedImage_isManifold [IsManifold ID ∞ N] {i : N → P} (hi : IsEmbedding i) :
    letI := nativeTwistedImageChart (D := D) hi
    IsManifold ID ∞ (NativeTwistedImage i) :=
  rangeManifold (D := D) (nativeTwistedEmbedding_isEmbedding hi)

def nativeTwistedImageParam {i : N → P} (hi : IsEmbedding i) :
    letI := nativeTwistedImageChart (D := D) hi
    N ≃ₘ⟮ID,ID⟯ (NativeTwistedImage i) := by
  letI := nativeTwistedImageChart (D := D) hi
  exact rangeParam (D := D) (nativeTwistedEmbedding_isEmbedding hi)

theorem nativeTwistedImage_inclusion_smooth {i : N → P} (hi : IsEmbedding i) (hs : ContMDiff ID I ∞ i) :
    letI := nativeTwistedImageChart (D := D) hi
    ContMDiff ID I ∞ (Subtype.val : NativeTwistedImage i → P) :=
  rangeInclusion_contMDiff (nativeTwistedEmbedding_isEmbedding hi)
    (nativeTwistedEmbedding_contMDiff hs)

theorem nativeTwistedImage_inclusion_jet_injective {i : N → P} (hi : IsEmbedding i)
    (hs : ContMDiff ID I ∞ i) (hj : ∀ x, Injective (mfderiv ID I i x)) :
    letI := nativeTwistedImageChart (D := D) hi
    ∀ z : NativeTwistedImage i, Injective (mfderiv ID I (Subtype.val : NativeTwistedImage i → P) z) :=
  rangeInclusion_jet_injective (nativeTwistedEmbedding_isEmbedding hi)
    (nativeTwistedEmbedding_contMDiff hs) (nativeTwistedEmbedding_jet_injective hs hj)

theorem nativeTwistedImage_lagrangian {i : N → P} (hi : IsEmbedding i)
    (hs : ContMDiff ID I ∞ i) (hY : nativeMarkedLagrangian (D := D) cotOriginalProductSum i) :
    letI := nativeTwistedImageChart (D := D) hi
    nativeMarkedLagrangian (D := D) cotOriginalProductDifference (Subtype.val : NativeTwistedImage i → P) := by
  letI := nativeTwistedImageChart (D := D) hi
  let e := nativeTwistedImageParam (D := D) hi
  intro z a b ha hb u
  obtain ⟨x,rfl⟩ := e.surjective z
  have h := rangeInclusion_jet_range (nativeTwistedEmbedding_isEmbedding hi)
    (nativeTwistedEmbedding_contMDiff hs) x
  change (Set.range (mfderiv ID I (Subtype.val : NativeTwistedImage i → P) (e x))) =
    Set.range (mfderiv ID I (nativeTwistedEmbedding i) x) at h
  change u ∈ Set.range (mfderiv ID I (Subtype.val : NativeTwistedImage i → P) (e x)) ↔
    ∀ v ∈ Set.range (mfderiv ID I (Subtype.val : NativeTwistedImage i → P) (e x)),
      cotOriginalProductDifference a b (nativeTwistedEmbedding i x) u v = 0
  rw [h]
  exact nativeTwistedEmbedding_lagrangian hs hY x a b ha hb u

#print axioms nativeTwistedEmbedding_range
#print axioms nativeTwistedImage_isManifold
#print axioms nativeTwistedImage_inclusion_smooth
#print axioms nativeTwistedImage_inclusion_jet_injective
#print axioms nativeTwistedImage_lagrangian
end CannasHarness.Smooth.Ch04ActualCotangentProduct
