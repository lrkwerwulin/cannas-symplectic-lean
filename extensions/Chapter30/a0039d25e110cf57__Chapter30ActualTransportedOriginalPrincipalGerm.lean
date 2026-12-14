import CannasHarness.Chapter30ActualNativeOrbitVerticalKernel
import CannasHarness.Chapter30ActualTransportedFixedOrbitAtlas
import CannasHarness.Chapter30ActualTransportedRestrictedRadical

/-! Original transported individual level and orbit quotient. The
actual ambient action restricts smoothly; reference freeness
transports literally. At any true orbit point the continuous
phase of the genuine centered section has the native inverse jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι G E F H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "q" => (bookBandOrbitClass G : Lt → Qt)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualTransportedPrincipalBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

include P in
/-- Actual freeness on the reference level goes to the same
literal target level along the exact original equivariant map. -/
theorem book_actual_transported_level_free
    (hFree : ∀ (g : G) (z : L₀), g • z = z → g = 1) :
    ∀ (g : G) (z : Lt), g • z = z → g = 1 := by
  intro g z hz
  let T := bookActualBandLayerHomeo P t
  apply hFree g (T.symm z)
  apply T.injective
  have hEq : T (g • T.symm z) = g • T (T.symm z) :=
    book_actual_band_layer_homeo_equivariant P t g (T.symm z)
  rw [T.apply_symm_apply] at hEq ⊢
  exact hEq.trans hz

section Native
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G]
local notation "IV" => 𝓘(ℝ,V)

/-- The actual jointly smooth ambient action restricts to the
actual native transported level, with no independently chosen
smooth level action supplied. -/
theorem book_actual_transported_level_action_smooth
    (hμ : Continuous μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2)) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ContMDiff ((IV).prod IF) IF ∞ (fun z : G×Lt => z.1 • z.2) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI : ChartedSpace (V×F) (G×Lt) := prodChartedSpace V G F Lt
  let act : G×Lt → Lt := fun z => z.1 • z.2
  let i : Lt → M := Subtype.val
  let j : G×Lt → G×M := fun z => (z.1,i z.2)
  have hI : ContMDiff IF IE ∞ i := book_actual_transported_level_inclusion_smooth t P hF
  have hJ : ContMDiff ((IV).prod IF) ((IV).prod IE) ∞ j :=
    contMDiff_fst.prodMk (hI.comp contMDiff_snd)
  have hSmooth : ContMDiff ((IV).prod IF) IE ∞ (i ∘ act) := hAct.comp hJ
  rw [← modelWithCornersSelf_prod] at hSmooth ⊢
  exact fun z => book_actual_transported_level_smooth_factor_at t P hμ hB act z (hSmooth z)

variable [CompleteSpace V] [CompleteSpace H] [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]

/-- There is a true centered phase chart at every original point,
whose actual phase/class inverse is native smooth at the marked
center. On the same quotient and transported level, the kernel
of the literal class derivative is exactly the marked native
orbit image. Principal or reduced data at the target are not
supplied. -/
theorem book_actual_transported_original_principal_germ
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (y : Lt)
    (hΩ : ∀ v : E, (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    let hFree := book_actual_transported_level_free t P hFree₀
    ∃ S : BookActualCenteredOrbitSection (E:=F) (H:=H) G y,
      ContMDiffAt IF ((IV).prod IH) ∞ (fun z : Lt => (S.phaseGerm hFree z,q z)) y ∧
      (mfderiv IF IH q y : F →L[ℝ] H).ker =
        (bookActualTransportedMarkedOrbitJet (F:=F) t P m y).range := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let hFree := book_actual_transported_level_free t P hFree₀
  let A := book_actual_transported_fixed_orbit_projection t P A₀
  let o : G → Lt := fun a => a • y
  let dO : V →L[ℝ] F := mfderiv IV IF o (1:G)
  let X := bookActualTransportedMarkedOrbitJet (F:=F) t P m y
  have hY : ContMDiffAt IV IE ∞ (fun a : G => a • y.val) (1:G) :=
    (hAct ((1:G),y.val)).comp (1:G) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hX : Injective X :=
    (book_actual_transported_restricted_radical t P m Ω hμ hF hB y hY hΩ hHam 0).1
  have hO : Injective dO := by
    intro a b hab
    apply m.symm.injective
    apply hX
    change dO (m (m.symm a)) = dO (m (m.symm b))
    rw [m.apply_symm_apply,m.apply_symm_apply]
    exact hab
  have hActL : ContMDiff ((IV).prod IF) IF ∞ (fun z : G×Lt => z.1 • z.2) :=
    book_actual_transported_level_action_smooth t P hμ.continuous hF hB hAct
  letI : ContinuousSMul G Lt := ⟨hActL.continuous⟩
  have hT (g : G) : ContMDiff IF IF ∞ (fun z : Lt => g • z) :=
    hActL.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨S⟩ := book_actual_fixed_orbit_centered_section G A hT y
  have hR : dO.range = X.range := by
    ext u
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨m.symm v,?_⟩
      change dO (m (m.symm v)) = u
      rw [m.apply_symm_apply]
      exact hv
    · rintro ⟨a,ha⟩
      exact ⟨m a,ha⟩
  exact ⟨S,S.phase_product_germ_smooth_at hFree A.smoothClass hActL hO,
    (S.projection_jet_kernel_eq_orbit hFree A.smoothClass hActL hO).trans hR⟩

end Native
end Cannas.ActualBookNearbyFree
