import CannasHarness.Chapter30ActualNativeJointBandSectionFamily
import CannasHarness.Chapter30ActualFixedNativePrincipalAtlas

/-! Smooth local sections on the literal band quotient, and
extension of the very same fixed-level section chosen in the
accepted old native principal family. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "H₁" => (bookActualMomentBandOrbitProduct P : Q_U ≃ₜ (Q₀ × C))
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IQ" => 𝓘(ℝ,H×Y)
local instance bookActualNativeAnchoredBandProductChart :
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

/-- The native projection on the physical band has actual
local sections through every quotient open patch. These are
constructed from the genuine original reference sections. -/
def bookActualNativeJointBandProjectionWithSections
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀)) :
    letI : ChartedSpace E U₀ := inferInstanceAs (ChartedSpace E ↥U)
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    BookFixedOrbitProjection (E:=E) (F:=H×Y) G (X:=U₀) := by
  letI : ChartedSpace E U₀ := inferInstanceAs (ChartedSpace E ↥U)
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  refine ⟨book_actual_native_joint_band_projection_smooth P hμ hF hB A₀,?_⟩
  intro q
  obtain ⟨V,hq,s,hs,hp⟩ := A₀.localSection (H₁ q).1
  exact ⟨bookActualNativeBandSectionBase P V,hq,bookActualNativeJointBandSection P V s,
    book_actual_native_joint_band_section_smooth P V hμ hF hB s hs,
    book_actual_native_joint_band_section_projection P V s hp⟩

variable (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "pt" => (bookBandOrbitClass G : Lt → Qt)

include hF hB in
/-- Extend a specified original native fixed-level section across
the very same band. At the anchor clock both the quotient point
and physical point agree literally with that particular section. -/
theorem book_actual_native_joint_band_extend_fixed_section (z : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    ∀ S : BookActualCenteredOrbitSection (E:=F) (H:=H) G z,
      ∃ (V : Opens Q₀) (s : V → L₀),
        let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
        (V : Set Q₀) = d ⁻¹' (S.base : Set Qt) ∧
        ContMDiff IH IF ∞ s ∧ (∀ q : V, p₀ (s q) = q.val) ∧
        ContMDiff (M:=↥(bookActualNativeBandSectionBase P V)) (M':=↥U) IQ IE ∞
          (bookActualNativeJointBandSection P V s) ∧
        (∀ q : bookActualNativeBandSectionBase P V,
          p_U (bookActualNativeJointBandSection P V s q) = q.val) ∧
        ∀ b : S.base, ∃ q : V, q.val = d.symm b.val ∧
          (bookActualNativeBandSectionBasePoint P V q t).val =
            bookActualNativeJointOrbitLayerIncl P t b.val ∧
          bookActualNativeJointBandSection P V s (bookActualNativeBandSectionBasePoint P V q t) =
            bookActualBandLayerIncl t (S.lift b) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  intro S
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
  let V : Opens Q₀ := ⟨d ⁻¹' S.base,S.base.isOpen.preimage d.continuous⟩
  let j : V → S.base := fun a => ⟨d a.val,a.property⟩
  let s : V → L₀ := fun a => e.symm (S.lift (j a))
  have hj : ContMDiff IH IH ∞ j :=
    (ContMDiff.subtypeVal_comp_iff S.base j).mp (d.contMDiff.comp contMDiff_subtype_val)
  have hs : ContMDiff IH IF ∞ s := e.symm.contMDiff.comp (S.smooth.comp hj)
  have hp (q : V) : p₀ (s q) = q.val := by
    apply d.injective
    have he : d (p₀ (s q)) = pt (e (s q)) := book_actual_transported_fixed_orbit_class t P (s q)
    have he' : e (s q) = S.lift (j q) := e.apply_symm_apply _
    exact he.trans ((congrArg pt he').trans (S.projection (j q)))
  refine ⟨V,s,rfl,hs,hp,book_actual_native_joint_band_section_smooth P V hμ hF hB s hs,
    book_actual_native_joint_band_section_projection P V s hp,?_⟩
  intro b
  have hd : d (d.symm b.val) = b.val := d.apply_symm_apply _
  let q : V := ⟨d.symm b.val,by change d (d.symm b.val) ∈ S.base; rw [hd]; exact b.property⟩
  have hb : j q = b := Subtype.ext hd
  refine ⟨q,rfl,?_,?_⟩
  · exact (book_actual_native_joint_band_section_fixed_base P V t q).trans
      (congrArg (bookActualNativeJointOrbitLayerIncl P t) hd)
  · have hES : e (s q) = S.lift b :=
      (e.apply_symm_apply (S.lift (j q))).trans (congrArg S.lift hb)
    exact (book_actual_native_joint_band_section_fixed_value P V t s q).trans
      (congrArg (bookActualBandLayerIncl t) hES)

end Cannas.ActualBookNearbyFree
