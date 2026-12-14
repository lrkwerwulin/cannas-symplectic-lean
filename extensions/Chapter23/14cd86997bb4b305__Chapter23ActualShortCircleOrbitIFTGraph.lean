import CannasHarness.Chapter23ActualShortCircleOrbitIntrinsic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Cannas §23.2 p.151 b010: the genuine short-circle orbit in its actual
ambient chart has a smooth normalized graph near each real-time center.
The graph is derived from the known nonzero derivative via real IFT. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth local graph of the original curve, with an exact normalized
horizontal readout and actual graph image. -/
structure NativeNormalizedCurveGraph (γ : ℝ → E) (t : ℝ) (S : Set ℝ) where
  readout : E →L[ℝ] ℝ
  parameter : OpenPartialHomeomorph ℝ ℝ
  timeWindow : Set ℝ
  baseWindow : Set ℝ
  graph : ℝ → E
  readout_velocity : readout (fderiv ℝ γ t 1) = 1
  parameter_apply : ∀ u, parameter u = readout (γ u - γ t)
  parameter_deriv : fderiv ℝ (parameter : ℝ → ℝ) t = ContinuousLinearMap.id ℝ ℝ
  time_open : IsOpen timeWindow
  time_center : t ∈ timeWindow
  time_in_source : timeWindow ⊆ parameter.source
  time_in_original : timeWindow ⊆ S
  base_open : IsOpen baseWindow
  base_center : 0 ∈ baseWindow
  base_eq : baseWindow = parameter '' timeWindow
  inverse_smooth : ContDiffOn ℝ ∞ (parameter.symm : ℝ → ℝ) baseWindow
  graph_smooth : ContDiffOn ℝ ∞ graph baseWindow
  graph_center : graph 0 = 0
  graph_vertical : ∀ b ∈ baseWindow, readout (graph b) = 0
  graph_image : γ '' timeWindow =
    (fun b : ℝ => γ t + b • (fderiv ℝ γ t 1) + graph b) '' baseWindow

/-- A nonzero actual curve derivative yields a graph with horizontal speed
one using a stock real local inverse; no graph or linear readout is supplied. -/
theorem exists_nativeNormalizedCurveGraph [FiniteDimensional ℝ E]
    (γ : ℝ → E) {t : ℝ} {S : Set ℝ} (hS : IsOpen S) (htS : t ∈ S)
    (hγ : ContDiffOn ℝ ∞ γ S) (hv : fderiv ℝ γ t 1 ≠ 0) :
    Nonempty (NativeNormalizedCurveGraph γ t S) := by
  let D := fderiv ℝ γ t
  let v := D (1 : ℝ)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let L : E →L[ℝ] ℝ := l.toContinuousLinearMap
  have hLv : L v = 1 := hl
  let g : ℝ → ℝ := fun u => L (γ u - γ t)
  have hg : ContDiffOn ℝ ∞ g S :=
    L.contDiff.comp_contDiffOn (hγ.sub contDiffOn_const)
  have hgat : ContDiffAt ℝ ∞ g t := (hg t htS).contDiffAt (hS.mem_nhds htS)
  have htDiff := (hγ t htS).contDiffAt (hS.mem_nhds htS)
  have hDg : HasFDerivAt g (L.comp D) t :=
    L.hasFDerivAt.comp t ((htDiff.differentiableAt (by simp)).hasFDerivAt.sub_const (γ t))
  have hLD : L.comp D = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro u
    have hu : (L.comp D) u = u • (L.comp D) (1 : ℝ) := by
      simpa only [smul_eq_mul, mul_one] using (L.comp D).map_smul u (1 : ℝ)
    rw [hu]
    change u * L v = u
    rw [hLv, mul_one]
  have hginv : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ ℝ) : ℝ →L[ℝ] ℝ) t := by
    change HasFDerivAt g (ContinuousLinearMap.id ℝ ℝ) t
    rw [← hLD]
    exact hDg
  let N := hgat.toOpenPartialHomeomorph g hginv (by simp)
  have htN : t ∈ N.source := hgat.mem_toOpenPartialHomeomorph_source hginv (by simp)
  have hN : (N : ℝ → ℝ) = g := rfl
  have hNt : N t = 0 := by rw [hN]; simp [g]
  let h : ℝ → ℝ := fun u => fderiv ℝ g u (1 : ℝ)
  have ht1 : h t = 1 := DFunLike.congr_fun hginv.fderiv (1 : ℝ)
  have hh : ContinuousAt h t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      (hgat.continuousAt_fderiv (by simp))
  have ht_ne : h t ∈ ({0} : Set ℝ)ᶜ := by simp [ht1]
  have hn : h ⁻¹' ({0} : Set ℝ)ᶜ ∈ 𝓝 t :=
    hh.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds ht_ne)
  obtain ⟨V, hVsub, hVo, htV⟩ := mem_nhds_iff.mp hn
  let I := (N.source ∩ S) ∩ V
  let J := N '' I
  have hIo : IsOpen I := (N.open_source.inter hS).inter hVo
  have htI : t ∈ I := ⟨⟨htN, htS⟩, htV⟩
  have hIN : I ⊆ N.source := fun _ hu => hu.1.1
  have hIS : I ⊆ S := fun _ hu => hu.1.2
  have hJo : IsOpen J := N.isOpen_image_of_subset_source hIo hIN
  have h0J : 0 ∈ J := ⟨t, htI, hNt⟩
  have hJN : J ⊆ N.target := by
    rintro _ ⟨u, hu, rfl⟩
    exact N.map_source (hIN hu)
  have hJI : MapsTo N.symm J I := by
    rintro _ ⟨u, hu, rfl⟩
    rwa [N.left_inv (hIN hu)]
  have hInv : ContDiffOn ℝ ∞ (N.symm : ℝ → ℝ) J := by
    intro b hb
    have hu := hJI hb
    have hu0 : h (N.symm b) ≠ 0 := hVsub hu.2
    have hc : ContDiffAt ℝ ∞ g (N.symm b) :=
      (hg _ (hIS hu)).contDiffAt (hS.mem_nhds (hIS hu))
    have hd : HasDerivAt g (h (N.symm b)) (N.symm b) :=
      (hc.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    have hdN : HasDerivAt N (h (N.symm b)) (N.symm b) := by rwa [hN]
    have hcN : ContDiffAt ℝ ∞ N (N.symm b) := by rwa [hN]
    exact (N.contDiffAt_symm_deriv hu0 (hJN hb) hdN hcN).contDiffWithinAt
  let G : ℝ → E := fun b => γ (N.symm b) - γ t - b • v
  have hGs : ContDiffOn ℝ ∞ G J :=
    ((hγ.comp hInv (fun _ hb => hIS (hJI hb))).sub contDiffOn_const).sub
      (contDiff_id.smul_const v).contDiffOn
  have h0inv : N.symm 0 = t := by
    rw [← hNt, N.left_inv htN]
  have hG0 : G 0 = 0 := by simp [G, h0inv]
  have hLgraph (b : ℝ) (hb : b ∈ J) : L (G b) = 0 := by
    have hb' : L (γ (N.symm b) - γ t) = b := N.right_inv (hJN hb)
    change L (γ (N.symm b) - γ t - b • v) = 0
    rw [map_sub, map_smul, hb', hLv, smul_eq_mul, mul_one, sub_self]
  have hsplit (b : ℝ) : γ t + b • v + G b = γ (N.symm b) := by
    dsimp [G]
    abel
  have hgraph : γ '' I = (fun b : ℝ => γ t + b • v + G b) '' J := by
    ext a
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨N u, ⟨u, hu, rfl⟩, ?_⟩
      change γ t + (N u) • v + G (N u) = γ u
      rw [hsplit, N.left_inv (hIN hu)]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨N.symm b, hJI hb, (hsplit b).symm⟩
  exact ⟨⟨L, N, I, J, G, hLv, fun _ => rfl, hginv.fderiv,
    hIo, htI, hIN, hIS, hJo, h0J, rfl, hInv, hGs, hG0, hLgraph, hgraph⟩⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable (P : ℝ) [AddAction (AddCircle P) M] [ContinuousVAdd (AddCircle P) M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

/-- The true ambient coordinate curve of the existing short-circle orbit map. -/
def actualShortOrbitAmbientCoordinateCurve (hP : 0 < P) (x : M)
    [Finite (pointStabilizer P x)] (t : ℝ) : ℝ → E :=
  let c := shortCircleOrbitInRealChart P hP x t
  extChartAt IM (c t) ∘ c

/-- Open parameter window: both the real time chart and the actual ambient
chart are valid, so no off-chart points are added to the graph. -/
def actualShortOrbitGraphParameterWindow (hP : 0 < P) (x : M)
    [Finite (pointStabilizer P x)] (t : ℝ) : Set ℝ :=
  let c := shortCircleOrbitInRealChart P hP x t
  (shortCircleOrbitTimeChart P hP x t).source ∩
    c ⁻¹' (chartAt E (c t)).source

/-- The exact actual short-orbit curve in the preferred ambient chart has
an actual normalized local smooth graph at every time representative. -/
theorem actual_shortOrbit_exists_nativeGraph [FiniteDimensional ℝ E] (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (t : ℝ) :
    Nonempty (NativeNormalizedCurveGraph (actualShortOrbitAmbientCoordinateCurve (E:=E) P hP x t) t
      (actualShortOrbitGraphParameterWindow (E:=E) P hP x t)) := by
  let c := shortCircleOrbitInRealChart P hP x t
  let e := extChartAt IM (c t)
  let S := actualShortOrbitGraphParameterWindow (E:=E) P hP x t
  have hc := (actual_short_circle_orbit_chart_derivative P hP hA x t).1
  have hcv := (actual_short_circle_orbit_chart_derivative P hP hA x t).2.2.1
  have hSo : IsOpen S :=
    (shortCircleOrbitTimeChart P hP x t).open_source.inter
      ((chartAt E (c t)).open_source.preimage hc.continuous)
  have htS : t ∈ S :=
    ⟨shortCircleOrbitTimeChart_center_mem P hP x t, mem_chart_source E (c t)⟩
  have hS : MapsTo c S (chartAt E (c t)).source := fun _ hu => hu.2
  have hgc : ContMDiffOn IR IM ∞ (e ∘ c) S :=
    contMDiffOn_extChartAt.comp hc.contMDiffOn hS
  have hγ : ContDiffOn ℝ ∞ (e ∘ c) S := hgc.contDiffOn
  have hvel :
      fderiv ℝ (e ∘ c) t (1 : ℝ) =
        (mfderiv IM IM e (c t)) (mfderiv IR IM c t (1 : ℝ)) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply t (mdifferentiableAt_extChartAt (hS htS))
      (hc.mdifferentiableAt (by simp)) (1 : ℝ)
  have hi : Injective (mfderiv IM IM e (c t)) :=
    (isInvertible_mfderiv_extChartAt (I:=IM) (x:=c t) (mem_extChartAt_source (c t))).injective
  have hn : fderiv ℝ (e ∘ c) t 1 ≠ 0 := by
    rw [hvel]
    intro h
    apply hcv
    apply hi
    exact h.trans (map_zero _).symm
  exact exists_nativeNormalizedCurveGraph (e ∘ c) hSo htS hγ hn

/-- The graph is exactly the same actual orbit intersected with an ambient
open neighborhood, not just a parametrized branch that might miss other
pieces of the orbit in that neighborhood. -/
theorem actual_shortOrbit_nativeGraph_ambient_intersection [FiniteDimensional ℝ E]
    (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (t : ℝ) :
    let c := shortCircleOrbitInRealChart P hP x t
    let γ := actualShortOrbitAmbientCoordinateCurve (E:=E) P hP x t
    ∃ G : NativeNormalizedCurveGraph γ t (actualShortOrbitGraphParameterWindow (E:=E) P hP x t),
      ∃ V : Set M, IsOpen V ∧ c t ∈ V ∧ V ⊆ (chartAt E (c t)).source ∧
        (extChartAt IM (c t)) '' (V ∩ actualPointOrbit P x) =
          (fun b : ℝ => γ t + b • (fderiv ℝ γ t 1) + G.graph b) '' G.baseWindow := by
  let c := shortCircleOrbitInRealChart P hP x t
  let γ := actualShortOrbitAmbientCoordinateCurve (E:=E) P hP x t
  let S := actualShortOrbitGraphParameterWindow (E:=E) P hP x t
  obtain ⟨G⟩ := actual_shortOrbit_exists_nativeGraph (E:=E) P hP hA x t
  let W := shortCircleOrbitTimeChart P hP x t
  let H := actualShortOrbitHomeo P hP x
  let O : Set (actualPointOrbit P x) := H '' (W '' G.timeWindow)
  have hGW : G.timeWindow ⊆ W.source :=
    fun _ hm => (show _ ∈ S from G.time_in_original hm).1
  have hOo : IsOpen O :=
    H.isOpenMap _ (W.isOpen_image_of_subset_source G.time_open hGW)
  obtain ⟨U, hUo, hU⟩ := (isOpen_induced_iff
    (f := (Subtype.val : actualPointOrbit P x → M))).mp hOo
  let V := U ∩ (chartAt E (c t)).source
  have heq : c '' G.timeWindow = V ∩ actualPointOrbit P x := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have huO : H (W u) ∈ O := ⟨W u, ⟨u, hu, rfl⟩, rfl⟩
      have huU : (H (W u) : M) ∈ U := by
        change H (W u) ∈ (Subtype.val : actualPointOrbit P x → M) ⁻¹' U
        rw [hU]
        exact huO
      exact ⟨⟨huU, (show u ∈ S from G.time_in_original hu).2⟩, (H (W u)).2⟩
    · rintro ⟨⟨hyU, _⟩, hyO⟩
      let y' : actualPointOrbit P x := ⟨y, hyO⟩
      have hy' : y' ∈ O := by
        rw [← hU]
        exact hyU
      obtain ⟨q, ⟨u, hu, rfl⟩, hEq⟩ := hy'
      exact ⟨u, hu, congrArg Subtype.val hEq⟩
  have hcentre : c t ∈ V ∩ actualPointOrbit P x := by
    rw [← heq]
    exact ⟨t, G.time_center, rfl⟩
  refine ⟨G, V, hUo.inter (chartAt E (c t)).open_source, hcentre.1, inter_subset_right, ?_⟩
  rw [← heq, Set.image_image]
  exact G.graph_image

#print axioms exists_nativeNormalizedCurveGraph
#print axioms actual_shortOrbit_exists_nativeGraph
#print axioms actual_shortOrbit_nativeGraph_ambient_intersection
end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
