import CannasHarness.Chapter30ActualBandLiteralPairInclusionJet

/-! Exactness for the actual native inclusion of the literal pair.
The two genuine base jets in the same tangent space of Q_U differ
by zero precisely on its tangent range. This is not an ambient
embedded-submanifold theorem or a change of the pair atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

section PairedLinearBookkeeping
variable {X V E D : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem pair_same_base_exact_linear
    (T : X×(V×V) →L[ℝ] D) (R : D →L[ℝ] X×(V×V)) (J : D →L[ℝ] E×E)
    (W₁ W₂ : X×V →L[ℝ] E) (R₁ R₂ : E →L[ℝ] X×V)
    (p₁ p₂ : E →L[ℝ] X)
    (hR : T.comp R = ContinuousLinearMap.id ℝ D)
    (hW₁ : R₁.comp W₁ = ContinuousLinearMap.id ℝ (X×V))
    (hW₂ : R₂.comp W₂ = ContinuousLinearMap.id ℝ (X×V))
    (hR₁ : W₁.comp R₁ = ContinuousLinearMap.id ℝ E)
    (hR₂ : W₂.comp R₂ = ContinuousLinearMap.id ℝ E)
    (hp₁ : p₁.comp W₁ = ContinuousLinearMap.fst ℝ X V)
    (hp₂ : p₂.comp W₂ = ContinuousLinearMap.fst ℝ X V)
    (hJ : ∀ w : X×(V×V), J (T w) = (W₁ (w.1,w.2.1), W₂ (w.1,w.2.2))) :
    Injective J ∧ J.range =
      (p₁.comp (ContinuousLinearMap.fst ℝ E E) - p₂.comp (ContinuousLinearMap.snd ℝ E E)).ker := by
  have hrep (d : D) : J d = (W₁ ((R d).1,(R d).2.1),W₂ ((R d).1,(R d).2.2)) :=
    (congrArg J (DFunLike.congr_fun hR d)).symm.trans (hJ (R d))
  have hinj₁ : Injective W₁ :=
    (show LeftInverse R₁ W₁ from fun w => DFunLike.congr_fun hW₁ w).injective
  have hinj₂ : Injective W₂ :=
    (show LeftInverse R₂ W₂ from fun w => DFunLike.congr_fun hW₂ w).injective
  constructor
  · intro d e he
    have hx := (hrep d).symm.trans (he.trans (hrep e))
    have h₁ := hinj₁ (congrArg (Prod.fst : E×E → E) hx)
    have h₂ := hinj₂ (congrArg (Prod.snd : E×E → E) hx)
    have hF : (R d).1 = (R e).1 := congrArg (Prod.fst : X×V → X) h₁
    have hG₁ : (R d).2.1 = (R e).2.1 := congrArg (Prod.snd : X×V → V) h₁
    have hG₂ : (R d).2.2 = (R e).2.2 := congrArg (Prod.snd : X×V → V) h₂
    have h : R d = R e := Prod.ext hF (Prod.ext hG₁ hG₂)
    exact (DFunLike.congr_fun hR d).symm.trans ((congrArg T h).trans (DFunLike.congr_fun hR e))
  · ext w
    change (∃ d, J d = w) ↔ p₁ w.1 - p₂ w.2 = 0
    constructor
    · rintro ⟨d,rfl⟩
      rw [hrep d]
      exact sub_eq_zero.mpr ((DFunLike.congr_fun hp₁ ((R d).1,(R d).2.1)).trans
        (DFunLike.congr_fun hp₂ ((R d).1,(R d).2.2)).symm)
    · intro h
      let s := R₁ w.1
      let t := R₂ w.2
      have hs : W₁ s = w.1 := DFunLike.congr_fun hR₁ w.1
      have ht : W₂ t = w.2 := DFunLike.congr_fun hR₂ w.2
      have h₁ : s.1 = p₁ w.1 := (DFunLike.congr_fun hp₁ s).symm.trans (congrArg p₁ hs)
      have h₂ : t.1 = p₂ w.2 := (DFunLike.congr_fun hp₂ t).symm.trans (congrArg p₂ ht)
      have hb : s.1 = t.1 := h₁.trans ((sub_eq_zero.mp h).trans h₂.symm)
      refine ⟨T (s.1,(s.2,t.2)),(hJ _).trans ?_⟩
      have htuple : ((s.1,t.2) : X×V) = t := Prod.ext hb rfl
      exact Prod.ext hs ((congrArg W₂ htuple).trans ht)

end PairedLinearBookkeeping

namespace BookActualNativeFiniteAnchoredPhaseCover

variable {ι G E F H V M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace G] [ChartedSpace V G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
  {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "S" => (A.literalFibrePairWindow)
local notation "X" => (H × BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "IJ" => (ModelWithCorners.prod IQ IV)
local notation "DP" => (fun u : U => (mfderiv IE IQ (fun b : U => p_U b) u : E →L[ℝ] X))

/-- The actual signed difference of the original projection jets
at both legs of the SAME original pair. Its common target tangent
is over their literal common point of Q_U. -/
def literalBandPairProjectionDifference (z : L) : E×E →L[ℝ] X :=
  let d₁ : E →L[ℝ] X := DP z.val.1
  let d₂ : E →L[ℝ] X := DP z.val.2
  (d₁.comp (ContinuousLinearMap.fst ℝ E E)) -
    (d₂.comp (ContinuousLinearMap.snd ℝ E E))
local notation "Δ" => (literalBandPairProjectionDifference (H:=H) (hInv:=hInv) (c:=c) (r:=r) (hμ:=hμ))

/-- In every genuine shared stock open the ambient inclusion jet
is injective and its range is exactly the kernel of the signed
original base difference. No ambient pullback dimension argument. -/
theorem literal_band_pair_inclusion_tangent_exact_on_stock
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (j : ↥A.centers) (z : S j) :
    Injective (A.literalBandPairInclusionTangent hMul hI hAct z.val) ∧
      (A.literalBandPairInclusionTangent hMul hI hAct z.val).range = (Δ z.val).ker := by
  let J := A.literalBandPairInclusionTangent hMul hI hAct z.val
  let u := A.literalBandPairStockFirst j z
  let v := A.literalBandPairStockSecond j z
  let T := A.literalBandPairStockTangentWrite j hMul hI hAct z
  let R := A.literalBandPairStockTangentRead j hMul hI hAct z
  let W₁ := A.literalBandStockTangentWrite j u
  let W₂ := A.literalBandStockTangentWrite j v
  let R₁ := A.literalBandStockTangentRead j u
  let R₂ := A.literalBandStockTangentRead j v
  have hr : T.comp R = ContinuousLinearMap.id ℝ (V×E) :=
    (A.literal_band_pair_stock_tangent_inverse j hMul hI hAct z).2
  have hu := A.literal_band_stock_tangent_inverse j u
  have hv := A.literal_band_stock_tangent_inverse j v
  have hpu := A.literal_band_stock_projection_mfderiv j u
  have hpv := A.literal_band_stock_projection_mfderiv j v
  have hJ (w : X×(V×V)) : J (T w) = (W₁ (w.1,w.2.1),W₂ (w.1,w.2.2)) :=
    DFunLike.congr_fun (A.literal_band_pair_inclusion_tangent_stock j hMul hI hAct z) w
  exact pair_same_base_exact_linear T R J W₁ W₂ R₁ R₂ (DP u.val) (DP v.val)
    hr hu.1 hv.1 hu.2 hv.2 hpu hpv hJ

/-- All original pairs are covered, so this is exactness for the
literal whole native pair manifold, without an embeddedness claim. -/
theorem literal_band_pair_inclusion_tangent_exact
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : L) :
    Injective (A.literalBandPairInclusionTangent hMul hI hAct z) ∧
      (A.literalBandPairInclusionTangent hMul hI hAct z).range = (Δ z).ker := by
  obtain ⟨j,hj⟩ := A.literal_fibre_pair_stock_window_cover z
  exact A.literal_band_pair_inclusion_tangent_exact_on_stock hMul hI hAct j ⟨z,hj⟩

/-- Use the genuine first-point horizontal lift with zero second
velocity, or vice versa. The second choice has the OPPOSITE sign. -/
theorem literal_band_pair_projection_difference_stock_sign (j : ↥A.centers) (z : S j) :
    let u := A.literalBandPairStockFirst j z
    let v := A.literalBandPairStockSecond j z
    let H₁ := (ContinuousLinearMap.inl ℝ E E).comp (A.literalBandStockHorizontalTangent j u)
    let H₂ := (ContinuousLinearMap.inr ℝ E E).comp (A.literalBandStockHorizontalTangent j v)
    (Δ z.val).comp H₁ = ContinuousLinearMap.id ℝ X ∧
      (Δ z.val).comp H₂ = -(ContinuousLinearMap.id ℝ X) := by
  let u := A.literalBandPairStockFirst j z
  let v := A.literalBandPairStockSecond j z
  let H₁ := A.literalBandStockHorizontalTangent j u
  let H₂ := A.literalBandStockHorizontalTangent j v
  let d₁ : E →L[ℝ] X := DP u.val
  let d₂ : E →L[ℝ] X := DP v.val
  have h₁ := (A.literal_band_stock_projection_split_and_phase_kernel j u).1
  have h₂ := (A.literal_band_stock_projection_split_and_phase_kernel j v).1
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change d₁ (H₁ x) - d₂ 0 = x
    rw [map_zero,sub_zero]
    exact DFunLike.congr_fun h₁ x
  · apply ContinuousLinearMap.ext
    intro x
    change d₁ 0 - d₂ (H₂ x) = -x
    rw [map_zero,zero_sub]
    exact congrArg Neg.neg (DFunLike.congr_fun h₂ x)

include A in
/-- The normal difference has an actual continuous-linear right
inverse at every original pair. This is pointwise tangent data. -/
theorem literal_band_pair_projection_difference_right_split (z : L) :
    ∃ T : X →L[ℝ] E×E, (Δ z).comp T = ContinuousLinearMap.id ℝ X := by
  obtain ⟨j,hj⟩ := A.literal_fibre_pair_stock_window_cover z
  let w : S j := ⟨z,hj⟩
  let u := A.literalBandPairStockFirst j w
  exact ⟨(ContinuousLinearMap.inl ℝ E E).comp (A.literalBandStockHorizontalTangent j u),
    (A.literal_band_pair_projection_difference_stock_sign j w).1⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
