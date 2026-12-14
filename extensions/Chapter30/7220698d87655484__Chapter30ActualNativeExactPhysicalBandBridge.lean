import CannasHarness.Chapter30ActualCanonicalPhysicalReducedLayer

/-! Exact smooth bridge for the already supplied physical
homeomorphism P, in the existing ambient open-subtype atlas.
No existence or new ambient flow theorem is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
local notation "Y" => (BookActualClockCoordinates ι)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
/-- The literal physical band with its original restricted action. -/
abbrev BookActualPhysicalBandCarrier (μ : M → BookActualClockCoordinates ι)
    (hInv : ∀ (g : G) x, μ (g • x) = μ x) (c : BookActualClockCoordinates ι) (r : ℝ) :=
  ↥(bookMomentBandAction μ hInv c r)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
variable (P : BookActualMomentBandHomeo μ hInv c r)

/-- The original physical band with the ambient open-subtype
chart, not a structure transported from the product. -/
def bookActualNativePhysicalBandOpens (hμ : Continuous μ) : Opens M :=
  ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩

/-- The second coordinate of the very same original inverse
homeomorphism is the physical centered moment, globally on its
original open domain. -/
theorem book_actual_exact_band_inverse_clock (b : U₀) :
    ((P.physical.symm b).2 : Y) = μ b.val - c := by
  let a := P.physical.symm b
  have h := congrArg (fun u : U₀ => μ u.val) (P.physical.apply_symm_apply b)
  change μ (P.physical a).val = μ b.val at h
  have hx : μ b.val = c+(a.2 : Y) := h.symm.trans (P.clock a.1 a.2)
  change (a.2:Y) = μ b.val-c
  rw [hx,add_sub_cancel_left]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E M]
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualNativeExactBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,BookActualClockCoordinates ι) ∞ μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous)
variable (hF : ContMDiff 𝓘(ℝ,F×BookActualClockCoordinates ι) 𝓘(ℝ,E) ∞
    (bookActualPhysicalBandAmbient P))
variable (hB : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
    (fun b : ↥(bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous) =>
      (P.physical.symm b).1))

include hF hB in
/-- A same-map adapter, not a duplicate ambient existence result:
both native directions belong to the actual physical P, using
the existing smooth first inverse component and original moment. -/
def bookActualExactNativePhysicalBandDiffeomorph :
    Diffeomorph IN IE (L₀ × C) U ∞ where
  toEquiv := P.physical.toEquiv
  contMDiff_toFun := by
    let f : L₀ × C → U := P.physical
    have hf : ContMDiff (M:=(L₀ × C)) (M':=↥U) IN IE ∞ f :=
      (ContMDiff.subtypeVal_comp_iff U f).mp hF
    exact hf
  contMDiff_invFun := by
    have hY : ContDiff ℝ ∞ (fun v : Y => v-c) := contDiff_id.sub contDiff_const
    have hi : ContMDiff IE IE ∞ (Subtype.val : U → M) := contMDiff_subtype_val
    have hShift : ContMDiff IE IY ∞ (fun b : U => μ b.val-c) :=
      hY.contMDiff.comp (hμ.comp hi)
    let f : U → C := fun b => (P.physical.symm b).2
    have he : (fun b : U => μ b.val-c) = Subtype.val ∘ f :=
      funext fun b => (book_actual_exact_band_inverse_clock P b).symm
    have hClk : ContMDiff (M:=↥U) (M':=↥C) IE IY ∞ f :=
      (ContMDiff.subtypeVal_comp_iff C f).mp (he ▸ hShift)
    let g : U → L₀ × C := fun b => ((P.physical.symm b).1,f b)
    have hProd : ContMDiff (M:=↥U) (M':=(L₀ × C)) IE ((IF).prod IY) ∞ g :=
      hB.prodMk hClk
    rw [modelWithCornersSelf_prod]
    exact hProd

theorem book_actual_exact_native_band_same_homeomorph :
    (bookActualExactNativePhysicalBandDiffeomorph P hμ hF hB).toHomeomorph = P.physical :=
  rfl

variable (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))

/-- On the actual original physical fixed fiber the true joint
inverse has exactly the old native layer inverse as its first
coordinate and the specified original clock as its second. -/
theorem book_actual_exact_native_band_layer_inverse (z : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    (bookActualExactNativePhysicalBandDiffeomorph P hμ hF hB).symm (bookActualBandLayerIncl t z) =
      ((bookActualTransportedLevelDiffeomorph (F:=F) t P).symm z,t) :=
  Prod.ext rfl (book_actual_band_layer_inverse_clock P t z)

include hF hB in
/-- The unchanged transported individual physical atlas embeds
smoothly into the actual ambient band at its own clock. -/
theorem book_actual_exact_native_band_layer_inclusion_smooth :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ContMDiff (M:=Lt) (M':=↥U) IF IE ∞ (bookActualBandLayerIncl t : Lt → U) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let d := bookActualExactNativePhysicalBandDiffeomorph P hμ hF hB
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let f : Lt → L₀ × C := fun z => (e.symm z,t)
  have hf : ContMDiff IF IN ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact e.symm.contMDiff.prodMk contMDiff_const
  have hEq : (bookActualBandLayerIncl t : Lt → U) = d ∘ f := by
    funext z
    exact (d.apply_symm_apply (bookActualBandLayerIncl t z)).symm.trans
      (congrArg (d : L₀ × C → U) (book_actual_exact_native_band_layer_inverse P hμ hF hB t z))
  exact Eq.mpr (congrArg (fun v : Lt → U => ContMDiff (M:=Lt) (M':=↥U) IF IE ∞ v) hEq)
    (d.contMDiff.comp hf)

end Cannas.ActualBookNearbyFree
