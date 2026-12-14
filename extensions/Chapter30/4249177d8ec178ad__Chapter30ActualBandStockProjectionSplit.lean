import CannasHarness.Chapter30ActualBandOpenNativeTangent

/-! Differentiate the actual original stock coordinates
on the physical band and its original quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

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
variable {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "X" => (H×Y)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IV" => 𝓘(ℝ,V)
local notation "IJ" => (ModelWithCorners.prod IQ IV)
local notation "DP" => (fun u : U => (mfderiv IE IQ (fun z : U => p_U z) u : E →L[ℝ] X))
variable (j : ↥A.centers)
local notation "J" => (A.chart j)
local notation "Z" => (O j.val × G)

/-- The actual physical inverse of the chosen original
stock product chart, valued in the same native U. -/
def literalBandStockWrite (q : Z) : U :=
  ((J).stockCoordinates.symm q).val

private theorem stockReadBase (w : W j.val) :
    ((J).stockCoordinates w).1.val = p_U w.val :=
  congrArg Subtype.val ((J).stock_coordinates_projects_exact w)

theorem literal_band_stock_write_base (q : Z) :
    p_U (A.literalBandStockWrite j q) = q.1.val :=
  (stockReadBase A j _).symm.trans
    (congrArg (fun z : Z => z.1.val) ((J).stockCoordinates.apply_symm_apply q))

theorem literal_band_stock_write_center (w : W j.val) :
    A.literalBandStockWrite j ((J).stockCoordinates w) = w.val :=
  congrArg Subtype.val ((J).stockCoordinates.symm_apply_apply w)

theorem literal_band_stock_write_smooth :
    ContMDiff IJ IE ∞ (A.literalBandStockWrite j) :=
  contMDiff_subtype_val.comp (J).stockCoordinates.symm.contMDiff

private theorem stockProjectionSmoothAt (w : W j.val) :
    ContMDiffAt IE IQ ∞ (fun u : U => p_U u) w.val := by
  have hE : (fun z : W j.val => p_U z.val) = (fun z : W j.val => ((J).stockCoordinates z).1.val) :=
    funext (fun z => (stockReadBase A j z).symm)
  have hv : ContMDiff IQ IQ ∞ (Subtype.val : O j.val → Q_U) := contMDiff_subtype_val
  have hf : ContMDiff IE IQ ∞ (fun z : W j.val => ((J).stockCoordinates z).1.val) :=
    hv.comp (contMDiff_fst.comp (J).stockCoordinates.contMDiff)
  exact contMDiffAt_subtype_iff.mp ((Eq.mpr
    (congrArg (fun f : W j.val → Q_U => ContMDiff IE IQ ∞ f) hE) hf) w)

/-- Differential of the true physical write map at this
actual physical point's stock readout. -/
def literalBandStockTangentWrite (w : W j.val) : (X×V) →L[ℝ] E :=
  mfderiv IJ IE (A.literalBandStockWrite j) ((J).stockCoordinates w)

/-- Differential of the matching stock chart at the same
point in the given open subtype. -/
def literalBandStockTangentRead (w : W j.val) : E →L[ℝ] (X×V) :=
  mfderiv IE IJ (J).stockCoordinates w

theorem literal_band_stock_tangent_inverse (w : W j.val) :
    (A.literalBandStockTangentRead j w).comp (A.literalBandStockTangentWrite j w) =
        ContinuousLinearMap.id ℝ (X×V) ∧
      (A.literalBandStockTangentWrite j w).comp (A.literalBandStockTangentRead j w) =
        ContinuousLinearMap.id ℝ E := by
  let e := (J).stockCoordinates
  let b : Z := e w
  let f : Z → W j.val := e.symm
  have hi : HasMFDerivAt IE IE (Subtype.val : W j.val → U) (f b) (ContinuousLinearMap.id ℝ E) :=
    book_hasMFDerivAt_native_open_subtype_val (W j.val) (f b)
  have hm := (hi.comp b (e.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  change (A.literalBandStockTangentWrite j w) =
    (ContinuousLinearMap.id ℝ E).comp (mfderiv IJ IE e.symm (e w)) at hm
  rw [ContinuousLinearMap.id_comp] at hm
  rw [hm]
  obtain ⟨h₁,h₂⟩ := book_native_mfderiv_two_sided_inverse e w
  exact ⟨h₂,h₁⟩

/-- The exact derivative of p_U in the true stock inverse
coordinates is the original base factor projection. -/
theorem literal_band_stock_projection_mfderiv (w : W j.val) :
    (DP w.val).comp (A.literalBandStockTangentWrite j w) = ContinuousLinearMap.fst ℝ X V := by
  let b : Z := (J).stockCoordinates w
  let f := A.literalBandStockWrite j
  let p : U → Q_U := fun u => p_U u
  have hF : MDifferentiableAt IJ IE f b :=
    (A.literal_band_stock_write_smooth j).mdifferentiableAt (by simp)
  have hb : f b = w.val := A.literal_band_stock_write_center j w
  have hP : MDifferentiableAt IE IQ p (f b) := by
    rw [hb]
    exact (stockProjectionSmoothAt A j w).mdifferentiableAt (by simp)
  have h := mfderiv_comp (I:=IJ) (I':=IE) (I'':=IQ) (f:=f) (g:=p) b hP hF
  have he : p ∘ f = fun v : Z => v.1.val := funext (A.literal_band_stock_write_base j)
  have hp₁ : HasMFDerivAt IJ IQ (Prod.fst : Z → O j.val) b (ContinuousLinearMap.fst ℝ X V) :=
    hasMFDerivAt_fst b
  have hi : HasMFDerivAt IQ IQ (Subtype.val : O j.val → Q_U) b.1 (ContinuousLinearMap.id ℝ X) :=
    book_hasMFDerivAt_native_open_subtype_val (O j.val) b.1
  have hp₂ := (hi.comp b hp₁).mfderiv
  have hc : (mfderiv IJ IQ (fun v : Z => v.1.val) b : X×V →L[ℝ] X) =
      ContinuousLinearMap.fst ℝ X V := hp₂.trans (ContinuousLinearMap.id_comp _)
  rw [he,hb,hc] at h
  exact h.symm

/-- True horizontal base lift chosen by this exact stock
chart, not a choice of a linear right inverse by axiom. -/
def literalBandStockHorizontalTangent (w : W j.val) : X →L[ℝ] E :=
  (A.literalBandStockTangentWrite j w).comp (ContinuousLinearMap.inl ℝ X V)

/-- The complementary pure phase tangent axis of the actual
physical stock chart. The next result identifies it with the
real infinitesimal orbit, not a dimension argument. -/
def literalBandStockPhaseTangent (w : W j.val) : V →L[ℝ] E :=
  (A.literalBandStockTangentWrite j w).comp (ContinuousLinearMap.inr ℝ X V)

theorem literal_band_stock_projection_split_and_phase_kernel (w : W j.val) :
    (DP w.val).comp (A.literalBandStockHorizontalTangent j w) = ContinuousLinearMap.id ℝ X ∧
    (DP w.val).ker = (A.literalBandStockPhaseTangent j w).range ∧
      Injective (A.literalBandStockPhaseTangent j w) := by
  let D := A.literalBandStockTangentWrite j w
  let T := A.literalBandStockTangentRead j w
  let B₀ := DP w.val
  have hD := A.literal_band_stock_projection_mfderiv j w
  have hL := (A.literal_band_stock_tangent_inverse j w).1
  have hR := (A.literal_band_stock_tangent_inverse j w).2
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hD (v,0)
  · constructor
    · ext v
      change B₀ v = 0 ↔ ∃ a : V, D (0,a) = v
      constructor
      · intro hv
        have hr : D (T v) = v := DFunLike.congr_fun hR v
        have h₀ : (T v).1 = 0 := (DFunLike.congr_fun hD (T v)).symm.trans ((congrArg B₀ hr).trans hv)
        have ht : (0,(T v).2) = T v := Prod.ext h₀.symm rfl
        exact ⟨(T v).2,(congrArg D ht).trans hr⟩
      · rintro ⟨a,rfl⟩
        exact DFunLike.congr_fun hD (0,a)
    · intro a b hab
      have h : T (D (0,a)) = T (D (0,b)) := congrArg T hab
      have ha : T (D (0,a)) = (0,a) := DFunLike.congr_fun hL (0,a)
      have hb : T (D (0,b)) = (0,b) := DFunLike.congr_fun hL (0,b)
      exact congrArg (Prod.snd : X×V → V) (ha.symm.trans (h.trans hb))

include A in
/-- Every actual original band point has such a true stock
right split; the map being differentiated is always p_U. -/
theorem literal_band_projection_has_tangent_right_split (u : U) :
    ∃ T : X →L[ℝ] E, (DP u).comp T = ContinuousLinearMap.id ℝ X := by
  obtain ⟨i,hi⟩ := A.stock_at_covers_original_band.1 u
  let w : W i.val := ⟨u,hi⟩
  exact ⟨A.literalBandStockHorizontalTangent i w,
    (A.literal_band_stock_projection_split_and_phase_kernel i w).1⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
