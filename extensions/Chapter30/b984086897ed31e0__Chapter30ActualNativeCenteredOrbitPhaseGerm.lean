import CannasHarness.Chapter30ActualFixedOrbitContinuousPhase
import CannasHarness.Chapter30ActualNativeSmoothInverseGerm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The actual compact free phase, not a chosen alternate chart,
is native smooth at the centered point. A triangular local inverse
recovers it from the actual group-by-section map. This supplies
the real vertical derivative witness, beyond existence of sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable {G E H X : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
variable {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
variable (hFree : ∀ (g : G) (z : X), g • z = z → g = 1)

/-- A global representative of the actual inverse phase germ.
Only its values on the original saturated open have geometric meaning. -/
def phaseGerm (z : X) : G := by
  classical
  exact if h : z ∈ S.saturation then S.phase hFree ⟨z,h⟩ else 1

theorem phase_germ_on_open (z : S.saturation) :
    S.phaseGerm hFree z.val = S.phase hFree z :=
  dif_pos z.property

theorem phase_germ_center : S.phaseGerm hFree x = 1 :=
  (S.phase_germ_on_open hFree ⟨x,S.memCenter⟩).trans (S.phase_center hFree)

theorem phase_germ_action : ∀ᶠ z in 𝓝 x, S.phaseGerm hFree z • S.germ (p z) = z := by
  have hx : x ∈ S.saturation := S.memCenter
  filter_upwards [S.saturation.isOpen.mem_nhds hx] with z hz
  let b : S.saturation := ⟨z,hz⟩
  change S.phaseGerm hFree b.val • S.germ (p b.val) = b.val
  have hLift : S.germ (p b.val) = S.lift (S.baseReadout b) :=
    S.germ_on_base (S.baseReadout b)
  rw [S.phase_germ_on_open hFree b,hLift]
  exact S.phase_spec hFree b

section Native

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [CompleteSpace H]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G] [T2Space X] [ContinuousSMul G X]
  [FiniteDimensional ℝ E]
local notation "IV" => 𝓘(ℝ,V)
local notation "Ix" => (ModelWithCorners.prod IV IQ)

omit [CompleteSpace H] [FiniteDimensional ℝ E] in
theorem phase_germ_continuousAt : ContinuousAt (S.phaseGerm hFree) x := by
  let z : S.saturation := ⟨x,S.memCenter⟩
  have hc : ContinuousAt (fun a : S.saturation => S.phaseGerm hFree a.val) z := by
    have he : (fun a : S.saturation => S.phaseGerm hFree a.val) = S.phase hFree :=
      funext (S.phase_germ_on_open hFree)
    rw [he]
    exact (S.phase_continuous hFree).continuousAt
  exact (S.saturation.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x:=z)).mp hc

/-- The exact actual phase and class together give a smooth
inverse germ of the true original group-by-section map. The
hypothesis is the actual native **orbit derivative** injectivity,
not the existence of an inverse phase. -/
theorem phase_product_germ_smooth_at
    (hp : ContMDiff IX IQ ∞ p)
    (hA : ContMDiff ((IV).prod IX) IX ∞ (fun z : G×X => z.1 • z.2))
    (hO : Injective (mfderiv IV IX (fun a : G => a • x) (1:G) : V →L[ℝ] E)) :
    ContMDiffAt IX Ix ∞ (fun z : X => (S.phaseGerm hFree z,p z)) x := by
  letI : ChartedSpace (V×H) (G×Q) := prodChartedSpace V G H Q
  letI : ChartedSpace (V×H) (V×Q) := prodChartedSpace V V H Q
  let o : G → X := fun a => a • x
  let dO : V →L[ℝ] E := mfderiv IV IX o (1:G)
  obtain ⟨L₀,hL₀⟩ := dO.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hO)
  let L : E →L[ℝ] V := ⟨L₀,L₀.continuous_of_finiteDimensional⟩
  have hL (v : V) : L (dO v) = v := congrArg (fun A : V →ₗ[ℝ] V => A v) hL₀
  let k := extChartAt IX x
  let ℓ : X → V := L ∘ k
  have hk : ContMDiffAt IX IX ∞ k x := contMDiffAt_extChartAt
  have hℓ : ContMDiffAt IX IV ∞ ℓ x :=
    (L.contDiff : ContDiff ℝ ∞ L).contMDiff.contMDiffAt.comp x hk
  have hkD : HasMFDerivAt IX IX k x (ContinuousLinearMap.id ℝ E) := by
    refine ⟨hk.continuousAt,?_⟩
    have hRange : range (IX : E → E) = univ := Set.range_id
    have hN : k.target ∈ 𝓝 (k x) := by
      simpa only [hRange,nhdsWithin_univ] using extChartAt_target_mem_nhdsWithin (I:=IX) x
    have hCoord : writtenInExtChartAt IX IX x k =ᶠ[𝓝 (k x)] id := by
      filter_upwards [hN] with v hv
      change k (k.symm v) = v
      exact k.right_inv hv
    exact ((hasFDerivAt_id (𝕜:=ℝ) (k x)).congr_of_eventuallyEq hCoord).hasFDerivWithinAt
  have hℓD : HasMFDerivAt IX IV ℓ x L := by
    refine (L.hasFDerivAt.hasMFDerivAt.comp x hkD).congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    rfl
  let w : G×Q := (1,p x)
  let f : G×Q → X := fun z => z.1 • S.germ z.2
  let j : G → G×Q := fun a => (a,p x)
  have hfx : f w = x := (one_smul G _).trans S.germ_center
  have hf : ContMDiffAt Ix IX ∞ f w := by
    have h₂ : ContMDiffAt Ix IX ∞ (fun z : G×Q => S.germ z.2) w :=
      S.germ_smooth_at.comp w contMDiffAt_snd
    exact (hA _).comp w (contMDiffAt_fst.prodMk h₂)
  let c : G×Q → V := ℓ ∘ f
  have hℓw : ContMDiffAt IX IV ∞ ℓ (f w) := by rw [hfx]; exact hℓ
  have hc : ContMDiffAt Ix IV ∞ c w := hℓw.comp w hf
  let D : (V×H) →L[ℝ] V := mfderiv Ix IV c w
  have hJ : HasMFDerivAt IV Ix j (1:G) (ContinuousLinearMap.inl ℝ V H) :=
    (hasMFDerivAt_id (I:=IV) (1:G)).prodMk (hasMFDerivAt_const (I:=IV) (I':=IQ) (p x) (1:G))
  have ho : ContMDiffAt IV IX ∞ o (1:G) :=
    (hA ((1:G),x)).comp (1:G) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hDx : HasMFDerivAt IX IV ℓ (o 1) L := by
    have hn : o 1 = x := one_smul G x
    rw [hn]
    exact hℓD
  have he : c ∘ j = ℓ ∘ o := by
    funext a
    change ℓ (a • S.germ (p x)) = ℓ (a • x)
    rw [S.germ_center]
  have hcD : HasMFDerivAt Ix IV c w D := (hc.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcdj := hcD.comp (1:G) hJ
  have hoday := hDx.comp (1:G) (ho.mdifferentiableAt (by simp)).hasMFDerivAt
  have hE : D.comp (ContinuousLinearMap.inl ℝ V H) = L.comp dO := by
    refine hcdj.mfderiv.symm.trans ?_
    have hF : (mfderiv IV IV (c ∘ j) (1:G) : V →L[ℝ] V) = mfderiv IV IV (ℓ ∘ o) (1:G) := by
      rw [he]
    exact hF.trans hoday.mfderiv
  have hHor (v : V) : D (v,0) = v := (DFunLike.congr_fun hE v).trans (hL v)
  let ψ : G×Q → V×Q := fun z => (c z,z.2)
  let J := bookActualPhaseTriangularJet (D.comp (ContinuousLinearMap.inr ℝ V H))
  have hψ : ContMDiffAt Ix Ix ∞ ψ w := hc.prodMk contMDiffAt_snd
  have hψD : HasMFDerivAt Ix Ix ψ w (J : (V×H) →L[ℝ] (V×H)) :=
    (hcD.prodMk (hasMFDerivAt_snd w)).congr_mfderiv (book_actual_phase_triangular_jet_block D hHor).symm
  have hψ' : ContMDiffAt 𝓘(ℝ,V×H) 𝓘(ℝ,V×H) ∞ ψ w := by
    rw [modelWithCornersSelf_prod]
    exact hψ
  have hψD' : HasMFDerivAt 𝓘(ℝ,V×H) 𝓘(ℝ,V×H) ψ w (J : (V×H) →L[ℝ] (V×H)) := by
    rw [modelWithCornersSelf_prod]
    exact hψD
  obtain ⟨R,hR,hLeft⟩ := book_actual_native_local_smooth_left_inverse ψ w J hψ' hψD'
  have hR' : ContMDiffAt Ix Ix ∞ R (ψ w) := by
    rw [← modelWithCornersSelf_prod]
    exact hR
  let η : X → G×Q := fun z => (S.phaseGerm hFree z,p z)
  let b : X → V×Q := fun z => (ℓ z,p z)
  have hηx : η x = w := Prod.ext (S.phase_germ_center hFree) rfl
  have hηC : ContinuousAt η x :=
    (S.phase_germ_continuousAt hFree).prodMk (book_band_orbit_class_continuous G).continuousAt
  have hb0 : b x = ψ w := congrArg (fun z : X => (ℓ z,p x)) hfx.symm
  have hb : ContMDiffAt IX Ix ∞ b x := hℓ.prodMk (hp x)
  have hLη : ∀ᶠ u in 𝓝 (η x), R (ψ u) = u := by
    rw [hηx]
    exact hLeft
  have hRη : ∀ᶠ z in 𝓝 x, R (ψ (η z)) = η z := hηC.eventually hLη
  have hEq : η =ᶠ[𝓝 x] R ∘ b := by
    filter_upwards [hRη,S.phase_germ_action hFree] with z hz hz'
    have hkEq : ψ (η z) = b z := congrArg (fun y : X => (ℓ y,p z)) hz'
    exact ((congrArg R hkEq).symm.trans hz).symm
  have hrb : ContMDiffAt Ix Ix ∞ R (b x) := by
    rw [hb0]
    exact hR'
  exact (hrb.comp x hb).congr_of_eventuallyEq hEq

end Native
end Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
