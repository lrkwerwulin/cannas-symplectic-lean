import CannasHarness.Chapter30ActualNativeExactPhysicalBandBridge

/-! A specified native smooth structure on the literal full-band
orbit quotient with its existing quotient topology. Its true
fixed-level inclusions use exactly the previously transported
individual quotient charts through the same book map P. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
open CannasHarness.Smooth

variable {ι G H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "ν" => (bookPhysicalBandOrbitMoment (μ:=μ) (hInv:=hInv) (c:=c) (r:=r))
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "H₁" => (bookActualMomentBandOrbitProduct P : Q_U ≃ₜ (Q₀ × C))
local instance bookActualNativeJointOrbitProductChart :
    ChartedSpace (H × BookActualClockCoordinates ι)
      (BookPhysicalMomentQuotient μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace H (BookPhysicalMomentQuotient μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

include P in
/-- The existing literal orbit quotient keeps its topology; only
the native charts from the verified same quotient homeomorphism
are specified. -/
@[implicit_reducible]
def bookActualNativeJointOrbitBandAtlas : ChartedSpace (H × Y) Q_U :=
  Ch09TransportedAtlas.chartedSpace (A:=Q_U) (B:=(Q₀ × C)) H₁ (ContinuousLinearEquiv.refl ℝ (H×Y))

theorem book_actual_native_joint_orbit_band_manifold [IsManifold IH ∞ Q₀] :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    IsManifold IQ ∞ Q_U := by
  letI : IsManifold IY ∞ (↥C) := inferInstance
  letI : IsManifold IQ ∞ (Q₀ × C) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I:=IH) (I':=IY) Q₀ (↥C)
  exact Ch09TransportedAtlas.manifold (A:=Q_U) (B:=(Q₀ × C)) H₁ (ContinuousLinearEquiv.refl ℝ (H×Y))

/-- The old literal quotient homeomorphism is now a native
diffeomorphism for this specified compatible structure. -/
def bookActualNativeJointOrbitBandDiffeomorph :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    Diffeomorph IQ IQ Q_U (Q₀ × C) ∞ := by
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  exact Ch09TransportedAtlas.diffeomorph (A:=Q_U) (B:=(Q₀ × C)) H₁ (ContinuousLinearEquiv.refl ℝ (H×Y))

theorem book_actual_native_joint_orbit_band_same_homeomorph :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    (bookActualNativeJointOrbitBandDiffeomorph (H:=H) P).toHomeomorph = H₁ :=
  rfl

/-- Native smoothness of the true descended ambient moment, not
a separate clock on an abstract replacement target. -/
theorem book_actual_native_joint_band_moment_smooth :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    ContMDiff (M:=Q_U) (M':=Y) IQ IY ∞ ν := by
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let d := bookActualNativeJointOrbitBandDiffeomorph (H:=H) P
  let f : Q₀ × C → Y := fun q => c+q.2.val
  have hc : ContDiff ℝ ∞ (fun a : Y => c+a) := contDiff_const.add contDiff_id
  have hf : ContMDiff IQ IY ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact hc.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)
  have he : ν = f ∘ d := funext (book_actual_moment_band_product_clock P)
  rw [he]
  exact hf.comp d.contMDiff

variable (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))

/-- The literal fixed-level quotient's inclusion into the whole
original band quotient, using the earlier same induced fibre. -/
def bookActualNativeJointOrbitLayerIncl (q : Qt) : Q_U :=
  (bookActualBandLayerQuotientFibreHomeo P t q).val

theorem book_actual_native_joint_orbit_layer_coordinates (q : Qt) :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    bookActualNativeJointOrbitBandDiffeomorph (H:=H) P
        (bookActualNativeJointOrbitLayerIncl P t q) =
      ((bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P).symm q,t) := by
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
  change H₁ ((H₁).symm (d.symm q,t)) = _
  exact (H₁).apply_symm_apply _

/-- Both native and topological compatibility of the inclusion
of the same genuine individual regular quotient. -/
theorem book_actual_native_joint_orbit_layer_smooth_embedding :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    ContMDiff IH IQ ∞ (bookActualNativeJointOrbitLayerIncl P t) ∧
      IsEmbedding (bookActualNativeJointOrbitLayerIncl P t) := by
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let d := bookActualNativeJointOrbitBandDiffeomorph (H:=H) P
  let e := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
  let f : Qt → Q₀ × C := fun q => (e.symm q,t)
  have hf : ContMDiff IH IQ ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact e.symm.contMDiff.prodMk contMDiff_const
  have he : bookActualNativeJointOrbitLayerIncl P t = d.symm ∘ f := by
    funext q
    exact (d.symm_apply_apply (bookActualNativeJointOrbitLayerIncl P t q)).symm.trans
      (congrArg d.symm (book_actual_native_joint_orbit_layer_coordinates P t q))
  refine ⟨he.symm ▸ d.symm.contMDiff.comp hf,?_⟩
  exact IsEmbedding.subtypeVal.comp (bookActualBandLayerQuotientFibreHomeo P t).isEmbedding

/-- The commuting square is the original representative, inside
the original global quotient relation. -/
theorem book_actual_native_joint_orbit_layer_class (z : Lt) :
    bookActualNativeJointOrbitLayerIncl P t (bookBandOrbitClass G z) =
      bookBandOrbitClass G (bookActualBandLayerIncl t z) :=
  book_actual_band_layer_quotient_fibre_inclusion P t z

end Cannas.ActualBookNearbyFree
