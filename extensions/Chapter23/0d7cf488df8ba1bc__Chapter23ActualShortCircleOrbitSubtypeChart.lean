import CannasHarness.Chapter23ActualShortCircleOrbitStraighten

/-! Cannas §23.2 p.151 b010: the actual horizontal orbit-subtype chart
has the same smooth parameter as the genuine shortened circle window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable (P : ℝ) [AddAction (AddCircle P) M] [ContinuousVAdd (AddCircle P) M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

/-- On the existing literal short circle and literal orbit subtype, the
ambient horizontal chart is an actual open partial homeomorphism and its
two coordinate changes to the original time window are the true normalized
parameter and its smooth inverse. -/
theorem actual_shortOrbit_horizontal_subtypeChart (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (t : ℝ) :
    let c := shortCircleOrbitInRealChart P hP x t
    let γ := actualShortOrbitAmbientCoordinateCurve (E:=E) P hP x t
    let W := shortCircleOrbitTimeChart P hP x t
    let H := actualShortOrbitHomeo P hP x
    ∃ (G : NativeNormalizedCurveGraph γ t (actualShortOrbitGraphParameterWindow (E:=E) P hP x t))
      (V : Set M) (hVo : IsOpen V),
      let Q := ((chartAt E (c t)).trans G.straightenChart).restrOpen V hVo
      ∃ F : OpenPartialHomeomorph (actualPointOrbit P x) ℝ,
        F.source = (Subtype.val : actualPointOrbit P x → M) ⁻¹' Q.source ∧
        F.target = G.baseWindow ∧ H (W t) ∈ F.source ∧ F (H (W t)) = 0 ∧
        (∀ p : actualPointOrbit P x, F p = (Q (p : M)).1) ∧
        (∀ b ∈ G.baseWindow, (F.symm b : M) = Q.symm (b, 0)) ∧
        G.timeWindow = W.source ∩ (H ∘ W) ⁻¹' F.source ∧
        MapsTo (H.symm ∘ F.symm) G.baseWindow W.target ∧
        EqOn (F ∘ H ∘ W) G.parameter G.timeWindow ∧
        EqOn (W.symm ∘ H.symm ∘ F.symm) G.parameter.symm G.baseWindow ∧
        ContDiffOn ℝ ∞ (F ∘ H ∘ W) G.timeWindow ∧
        ContDiffOn ℝ ∞ (W.symm ∘ H.symm ∘ F.symm) G.baseWindow := by
  let c := shortCircleOrbitInRealChart P hP x t
  let γ := actualShortOrbitAmbientCoordinateCurve (E:=E) P hP x t
  let S := actualShortOrbitGraphParameterWindow (E:=E) P hP x t
  let W := shortCircleOrbitTimeChart P hP x t
  let H := actualShortOrbitHomeo P hP x
  obtain ⟨G,V,hVo,hQt,hQ0,_,_,hQflat,_⟩ :=
    actual_shortOrbit_straightened_ambient P hP hA x t
  let e := chartAt E (c t)
  let Q := (e.trans G.straightenChart).restrOpen V hVo
  have hQ (y : M) : Q y = G.straighten (e y) := rfl
  have hγe (u : ℝ) : e (c u) = γ u := rfl
  have hT (u : ℝ) (hu : u ∈ G.timeWindow) : u ∈ W.source ∧ c u ∈ e.source :=
    show u ∈ S from G.time_in_original hu
  have hTimage (u : ℝ) (hu : u ∈ G.timeWindow) : G.parameter u ∈ G.baseWindow := by
    rw [G.base_eq]
    exact ⟨u,hu,rfl⟩
  have hBack (b : ℝ) (hb : b ∈ G.baseWindow) :
      G.parameter.symm b ∈ G.timeWindow ∧ G.parameter (G.parameter.symm b) = b := by
    rw [G.base_eq] at hb
    obtain ⟨u,hu,rfl⟩ := hb
    rw [G.parameter.left_inv (G.time_in_source hu)]
    exact ⟨hu,rfl⟩
  have hQtime (u : ℝ) (hu : u ∈ G.timeWindow) :
      Q (c u) = (G.parameter u, 0) := by
    have hy : γ u ∈ (fun b : ℝ => γ t + b • fderiv ℝ γ t 1 + G.graph b) '' G.baseWindow := by
      rw [← G.graph_image]
      exact ⟨u,hu,rfl⟩
    obtain ⟨b,hb,hby⟩ := hy
    have hpar : G.parameter u = b := by
      rw [G.parameter_apply]
      change G.readout (γ u - γ t) = b
      rw [← hby]
      have heq : γ t + b • fderiv ℝ γ t 1 + G.graph b - γ t =
          b • fderiv ℝ γ t 1 + G.graph b := by abel
      rw [heq,map_add,map_smul,G.readout_velocity,G.graph_vertical b hb]
      simp
    calc
      Q (c u) = G.straighten (γ u) := by rw [hQ,hγe]
      _ = G.straighten (γ t + b • fderiv ℝ γ t 1 + G.graph b) :=
        congrArg G.straighten hby.symm
      _ = (b,0) := G.straighten_graph hb
      _ = (G.parameter u,0) := congrArg (fun a : ℝ => (a,(0 : G.readout.ker))) hpar.symm
  have hQsource (u : ℝ) (hu : u ∈ G.timeWindow) : c u ∈ Q.source := by
    have hmem : (G.parameter u, (0 : G.readout.ker)) ∈
        Q '' (Q.source ∩ actualPointOrbit P x) := by
      rw [hQflat]
      exact ⟨G.parameter u,hTimage u hu,rfl⟩
    obtain ⟨y,⟨hy,_⟩,hyQ⟩ := hmem
    have hyE : y ∈ e.source := (show y ∈ (e.source ∩ _) ∩ V from hy).1.1
    have heqQ : Q (c u) = Q y := (hQtime u hu).trans hyQ.symm
    simp only [hQ] at heqQ
    have heq : e (c u) = e y := by
      simpa only [G.unstraighten_straighten] using congrArg G.unstraighten heqQ
    have hcy : c u = y := e.injOn (hT u hu).2 hyE heq
    rwa [hcy]
  have hQcoord (p : actualPointOrbit P x) (hp : (p : M) ∈ Q.source) :
      (Q (p : M)).1 ∈ G.baseWindow ∧ (Q (p : M)).2 = 0 := by
    have hmem : Q (p : M) ∈ Q '' (Q.source ∩ actualPointOrbit P x) :=
      ⟨(p : M),⟨hp,p.property⟩,rfl⟩
    rw [hQflat] at hmem
    obtain ⟨b,hb,heq⟩ := hmem
    rw [← heq]
    exact ⟨hb,rfl⟩
  let F : OpenPartialHomeomorph (actualPointOrbit P x) ℝ :=
    { toPartialEquiv := {
        toFun := fun p => (Q (p : M)).1
        invFun := fun b => H (W (G.parameter.symm b))
        source := (Subtype.val : actualPointOrbit P x → M) ⁻¹' Q.source
        target := G.baseWindow
        map_source' := fun p hp => (hQcoord p hp).1
        map_target' := fun b hb => hQsource _ (hBack b hb).1
        left_inv' := by
          intro p hp
          have hpQ := hQcoord p hp
          have hb := hBack (Q (p : M)).1 hpQ.1
          apply Subtype.ext
          apply Q.injOn (hQsource _ hb.1) hp
          rw [hQtime _ hb.1,hb.2]
          exact Prod.ext rfl hpQ.2.symm
        right_inv' := by
          intro b hb
          change (Q (c (G.parameter.symm b))).1 = b
          rw [hQtime _ (hBack b hb).1,(hBack b hb).2] }
      open_source := Q.open_source.preimage continuous_subtype_val
      open_target := G.base_open
      continuousOn_toFun := continuous_fst.comp_continuousOn
        (Q.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp))
      continuousOn_invFun := H.continuous.comp_continuousOn
        (W.continuousOn.comp G.inverse_smooth.continuousOn (fun b hb => (hT _ (hBack b hb).1).1)) }
  have hF (p : actualPointOrbit P x) : F p = (Q (p : M)).1 := rfl
  have hFi (b : ℝ) : F.symm b = H (W (G.parameter.symm b)) := rfl
  have hFs : F.source = (Subtype.val : actualPointOrbit P x → M) ⁻¹' Q.source := rfl
  have hFt : F.target = G.baseWindow := rfl
  have hFiQ (b : ℝ) (hb : b ∈ G.baseWindow) : (F.symm b : M) = Q.symm (b, 0) := by
    change c (G.parameter.symm b) = Q.symm (b,0)
    have hQB : Q (c (G.parameter.symm b)) = (b,0) :=
      (hQtime _ (hBack b hb).1).trans
        (congrArg (fun a : ℝ => (a,(0 : G.readout.ker))) (hBack b hb).2)
    rw [← hQB]
    exact (Q.left_inv (hQsource _ (hBack b hb).1)).symm
  have hEach (u : ℝ) : (F ∘ H ∘ W) u = G.parameter u := by
    change (Q (c u)).1 = G.parameter u
    rw [hQ,G.parameter_apply]
    rfl
  have hWin : G.timeWindow = W.source ∩ (H ∘ W) ⁻¹' F.source := by
    ext u
    constructor
    · intro hu
      exact ⟨(hT u hu).1,hQsource u hu⟩
    · rintro ⟨huW,huF⟩
      have hb : G.parameter u ∈ G.baseWindow := by
        rw [← hEach]
        exact F.map_source huF
      have hu' : G.parameter.symm (G.parameter u) ∈ G.timeWindow := (hBack _ hb).1
      have hL : F.symm (F (H (W u))) = H (W u) := F.left_inv huF
      rw [hFi, (show F (H (W u)) = G.parameter u from hEach u)] at hL
      have hW := H.injective hL
      have heq := W.injOn (hT _ hu').1 huW hW
      rwa [heq] at hu'
  have hWback : MapsTo (H.symm ∘ F.symm) G.baseWindow W.target := by
    intro b hb
    change H.symm (F.symm b) ∈ W.target
    rw [hFi,H.symm_apply_apply]
    exact W.map_source ((hT _ (hBack b hb).1).1)
  have hBBack : EqOn (W.symm ∘ H.symm ∘ F.symm) G.parameter.symm G.baseWindow := by
    intro b hb
    change W.symm (H.symm (F.symm b)) = G.parameter.symm b
    rw [hFi,H.symm_apply_apply,W.left_inv ((hT _ (hBack b hb).1).1)]
  have hc := (actual_short_circle_orbit_chart_derivative P hP hA x t).1
  have hγ : ContDiffOn ℝ ∞ γ G.timeWindow := by
    have hh : ContMDiffOn IR IM ∞ (extChartAt IM (c t) ∘ c) G.timeWindow :=
      contMDiffOn_extChartAt.comp hc.contMDiffOn (fun u hu => (hT u hu).2)
    exact hh.contDiffOn
  have hpar : ContDiffOn ℝ ∞ (G.parameter : ℝ → ℝ) G.timeWindow :=
    (G.readout.contDiff.comp_contDiffOn (hγ.sub contDiffOn_const)).congr
      (fun b _ => G.parameter_apply b)
  refine ⟨G,V,hVo,F,hFs,hFt,hQt,?_,hF,hFiQ,hWin,hWback,fun u _ => hEach u,hBBack,
    hpar.congr (fun u _ => hEach u),G.inverse_smooth.congr hBBack⟩
  change (Q (c t)).1 = 0
  rw [hQ0]

#print axioms actual_shortOrbit_horizontal_subtypeChart

end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
