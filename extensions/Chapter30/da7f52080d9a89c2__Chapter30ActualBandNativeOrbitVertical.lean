import CannasHarness.Chapter30ActualBandStockProjectionSplit

/-! The true orbit derivative is the stock phase axis,
with its actual right translation at the point's phase. -/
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

local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- The literal original orbit derivative at the identity,
valued in the actual native physical open U. -/
def literalBandOrbitTangent (u : U) : V →L[ℝ] E :=
  mfderiv IV IE (fun g : G => aU g u) (1:G)

local notation "DO" => (literalBandOrbitTangent (V:=V) (E:=E) (hInv:=hInv) (c:=c) (r:=r) (hμ:=hμ))

private def stockRightTranslateDiffeomorph
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2)) (b : G) : Diffeomorph IV IV G G ∞ := by
  let d : G ≃ G := {
    toFun := fun g => g*b
    invFun := fun g => g*b⁻¹
    left_inv := fun g => by change (g*b)*b⁻¹ = g; rw [mul_assoc,mul_inv_cancel,mul_one]
    right_inv := fun g => by change (g*b⁻¹)*b = g; rw [mul_assoc,inv_mul_cancel,mul_one] }
  have h₁ : ContMDiff IV IV ∞ (fun g : G => g*b) :=
    hMul.comp (contMDiff_id.prodMk contMDiff_const)
  have h₂ : ContMDiff IV IV ∞ (fun g : G => g*b⁻¹) :=
    hMul.comp (contMDiff_id.prodMk contMDiff_const)
  exact ⟨d,h₁,h₂⟩

/-- The exact orbit jet is the true chart phase lift
composed with the derivative of RIGHT multiplication by
this point's actual stock phase. The action itself is on
the left, g ↦ g*f(u); no commutativity, trivial center
phase or linearized action is assumed. -/
theorem literal_band_stock_phase_tangent_matches_orbit
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2)) (w : W j.val) :
    DO w.val = (A.literalBandStockPhaseTangent j w).comp
      (mfderiv IV IV (fun g : G => g*((J).stockCoordinates w).2) (1:G)) := by
  let e := (J).stockCoordinates
  let b := e w
  let R := stockRightTranslateDiffeomorph hMul b.2
  let N (g : G) : Z := (b.1,R g)
  let f := A.literalBandStockWrite j
  let D := (mfderiv IV IV R (1:G) : V →L[ℝ] V)
  have hNb : N (1:G) = b := Prod.ext rfl (one_mul b.2)
  have hR : HasMFDerivAt IV IV R (1:G) D :=
    (R.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hN : HasMFDerivAt IV IJ N (1:G) ((ContinuousLinearMap.inr ℝ X V).comp D) := by
    apply ((hasMFDerivAt_const (I:=IV) (I':=IQ) b.1 (1:G)).prodMk hR).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro d
    rfl
  have he : f ∘ N = fun g : G => aU g w.val := by
    funext g
    obtain ⟨hg,hh⟩ := (J).stock_coordinates_left g w
    let z : W j.val := ⟨aU g w.val,hg⟩
    exact (congrArg f hh.symm).trans (congrArg Subtype.val (e.symm_apply_apply z))
  have hf : MDifferentiableAt IJ IE f (N (1:G)) :=
    (A.literal_band_stock_write_smooth j).mdifferentiableAt (by simp)
  have h := mfderiv_comp (I:=IV) (I':=IJ) (I'':=IE) (f:=N) (g:=f) (1:G) hf hN.mdifferentiableAt
  rw [he,hNb,hN.mfderiv] at h
  apply ContinuousLinearMap.ext
  intro v
  exact DFunLike.congr_fun h v

/-- At each exact chart representative the kernel of the
literal full band projection is exactly the range of the
actual orbit jet, and that jet is injective. -/
theorem literal_band_stock_projection_kernel_actual_orbit
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2)) (w : W j.val) :
    (DP w.val).ker = (DO w.val).range ∧ Function.Injective (DO w.val) := by
  let b := (J).stockCoordinates w
  let R := stockRightTranslateDiffeomorph hMul b.2
  let D : V →L[ℝ] V := mfderiv IV IV R (1:G)
  let E₀ : V →L[ℝ] V := mfderiv IV IV R.symm (R (1:G))
  let B₀ := A.literalBandStockPhaseTangent j w
  have ⟨hEI,hIE⟩ := book_native_mfderiv_two_sided_inverse R (1:G)
  have hD : DO w.val = B₀.comp D := A.literal_band_stock_phase_tangent_matches_orbit j hMul w
  obtain ⟨_,hk,hinj⟩ := A.literal_band_stock_projection_split_and_phase_kernel j w
  have hRange : (DO w.val).range = B₀.range := by
    rw [hD]
    ext y
    change (∃ a : V, B₀ (D a) = y) ↔ ∃ d : V, B₀ d = y
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨D a,ha⟩
    · rintro ⟨d,hd⟩
      exact ⟨E₀ d,(congrArg B₀ (DFunLike.congr_fun hIE d)).trans hd⟩
  refine ⟨hk.trans hRange.symm,?_⟩
  rw [hD]
  intro v w hvw
  have h := hinj hvw
  exact (DFunLike.congr_fun hEI v).symm.trans ((congrArg E₀ h).trans (DFunLike.congr_fun hEI w))

include A in
/-- Global pointwise statement on the same actual physical
band, using a chart containing the requested point. No
smooth subbundle or embedded regular-fiber claim here. -/
theorem literal_band_projection_vertical_actual_orbit
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2)) (u : U) :
    (DP u).ker = (DO u).range ∧ Function.Injective (DO u) := by
  obtain ⟨i,hi⟩ := A.stock_at_covers_original_band.1 u
  let w : W i.val := ⟨u,hi⟩
  exact A.literal_band_stock_projection_kernel_actual_orbit i hMul w

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
