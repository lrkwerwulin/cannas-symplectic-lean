import CannasHarness.Chapter30ActualNativeJointBandProjection

/-! Lift an actual reference quotient section to a genuinely
jointly smooth family on an open in the original band quotient.
Its same-clock restrictions are literal previous native layers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (P : BookActualMomentBandHomeo μ hInv c r)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "H₁" => (bookActualMomentBandOrbitProduct P : Q_U ≃ₜ (Q₀ × C))

/-- The actual jointly open base of the family, as a subset of
the original full-band quotient, not a copied product type. -/
def bookActualNativeBandSectionBase (V : Opens Q₀) : Opens Q_U :=
  ⟨(fun q : Q_U => (H₁ q).1) ⁻¹' V,V.isOpen.preimage (continuous_fst.comp (H₁).continuous)⟩

variable (V : Opens (BookPhysicalMomentQuotient μ hInv c))
local notation "W" => (bookActualNativeBandSectionBase P V)

/-- Evaluating a reference section at the actual inverse base
coordinate, and using P at the actual inverse clock. -/
def bookActualNativeJointBandSection (s : V → L₀) (q : W) : U₀ :=
  P.physical (s ⟨(H₁ q.val).1,q.property⟩,(H₁ q.val).2)

/-- The literal point on a fixed clock in the actual band open. -/
def bookActualNativeBandSectionBasePoint (q : V)
    (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) : W :=
  ⟨(H₁).symm (q.val,t),by
    change (H₁ ((H₁).symm (q.val,t))).1 ∈ V
    rw [(H₁).apply_symm_apply]
    exact q.property⟩

theorem book_actual_native_joint_band_section_projection
    (s : V → L₀) (hs : ∀ q : V, p₀ (s q) = q.val) (q : W) :
    p_U (bookActualNativeJointBandSection P V s q) = q.val := by
  let b : V := ⟨(H₁ q.val).1,q.property⟩
  let t := (H₁ q.val).2
  apply (H₁).injective
  change H₁ (p_U (P.physical (s b,t))) = H₁ q.val
  exact (book_actual_moment_band_product_repr P (s b) t).trans (Prod.ext (hs b) rfl)

section Smooth
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [ChartedSpace E M] [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local instance bookActualNativeBandSectionSourceProduct :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local instance bookActualNativeBandSectionTargetProduct :
    ChartedSpace (H × BookActualClockCoordinates ι)
      (BookPhysicalMomentQuotient μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace H (BookPhysicalMomentQuotient μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,BookActualClockCoordinates ι) ∞ μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous)
variable (hF : ContMDiff 𝓘(ℝ,F×BookActualClockCoordinates ι) 𝓘(ℝ,E) ∞
    (bookActualPhysicalBandAmbient P))
variable (hB : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
    (fun b : ↥(bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ.continuous) =>
      (P.physical.symm b).1))

include hF hB in
/-- Genuine joint smoothness of the same original section in
base and clock, on the actual open in the literal band quotient. -/
theorem book_actual_native_joint_band_section_smooth
    (s : V → L₀) (hs : ContMDiff IH IF ∞ s) :
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    ContMDiff (M:=↥W) (M':=↥U) IQ IE ∞ (bookActualNativeJointBandSection P V s) := by
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let d := bookActualNativeJointOrbitBandDiffeomorph (H:=H) P
  let e := bookActualExactNativePhysicalBandDiffeomorph P hμ hF hB
  let f : W → Q₀ × C := fun q => H₁ q.val
  have hf : ContMDiff IQ IQ ∞ f := d.contMDiff.comp contMDiff_subtype_val
  have hh : ContMDiff IQ ((IH).prod IY) ∞ f := by
    simpa only [modelWithCornersSelf_prod] using hf
  let g : W → V := fun q => ⟨(f q).1,q.property⟩
  have hFst : ContMDiff (M:=(Q₀ × C)) (M':=Q₀) ((IH).prod IY) IH ∞
      (Prod.fst : Q₀ × C → Q₀) := contMDiff_fst
  have hg : ContMDiff IQ IH ∞ g :=
    (ContMDiff.subtypeVal_comp_iff V g).mp (hFst.comp hh)
  have hSnd : ContMDiff (M:=(Q₀ × C)) (M':=↥C) ((IH).prod IY) IY ∞
      (Prod.snd : Q₀ × C → C) := contMDiff_snd
  have ht : ContMDiff (M:=↥W) (M':=↥C) IQ IY ∞ ((Prod.snd : Q₀ × C → C) ∘ f) :=
    hSnd.comp hh
  let j : W → L₀ × C := fun q => (s (g q),(f q).2)
  have hj : ContMDiff IQ IN ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact (hs.comp hg).prodMk ht
  exact e.contMDiff.comp hj

variable (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))

/-- On each actual clock the family's physical value is exactly the
native transported section through the existing individual level. -/
theorem book_actual_native_joint_band_section_fixed_value (s : V → L₀) (q : V) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    bookActualNativeJointBandSection P V s (bookActualNativeBandSectionBasePoint P V q t) =
      bookActualBandLayerIncl t (bookActualTransportedLevelDiffeomorph (F:=F) t P (s q)) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let a := bookActualNativeBandSectionBasePoint P V q t
  have ha : H₁ a.val = (q.val,t) := (H₁).apply_symm_apply (q.val,t)
  let b : V := ⟨(H₁ a.val).1,a.property⟩
  have hb : b = q := Subtype.ext (congrArg Prod.fst ha)
  have ht : (H₁ a.val).2 = t := congrArg Prod.snd ha
  apply Subtype.ext
  change (P.physical (s b,(H₁ a.val).2)).val = (P.physical (s q,t)).val
  rw [hb,ht]

/-- The basepoint used in the joint family is the same actual
fixed-level orbit representative in the native band quotient. -/
theorem book_actual_native_joint_band_section_fixed_base (q : V) :
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    (bookActualNativeBandSectionBasePoint P V q t).val =
      bookActualNativeJointOrbitLayerIncl P t
        (bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P q.val) := by
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
  apply (H₁).injective
  change H₁ ((H₁).symm (q.val,t)) = H₁ (bookActualNativeJointOrbitLayerIncl P t (d q.val))
  rw [(H₁).apply_symm_apply]
  exact (congrArg (fun b : Q₀ => (b,t)) (d.symm_apply_apply q.val).symm).trans
    (book_actual_native_joint_orbit_layer_coordinates P t (d q.val)).symm

end Smooth
end Cannas.ActualBookNearbyFree
