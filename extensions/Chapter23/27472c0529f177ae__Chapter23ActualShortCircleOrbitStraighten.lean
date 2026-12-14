import CannasHarness.Chapter23ActualShortCircleOrbitIFTGraph

/-! Cannas §23.2 p.151 b010: straighten the literal finite-stabilizer
short-circle orbit graph by the explicit smooth product shear. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {γ : ℝ → E} {t : ℝ} {S : Set ℝ}

namespace NativeNormalizedCurveGraph

/-- The transverse remainder of the exact normalized velocity splitting. -/
def remainder (G : NativeNormalizedCurveGraph γ t S) : E →L[ℝ] G.readout.ker :=
  G.readout.projKerOfRightInverse
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ γ t 1)) (by
      intro b
      change G.readout (b • fderiv ℝ γ t 1) = b
      rw [map_smul, G.readout_velocity, smul_eq_mul, mul_one])

@[simp] theorem coe_remainder (G : NativeNormalizedCurveGraph γ t S) (y : E) :
    (G.remainder y : E) = y - G.readout y • fderiv ℝ γ t 1 := rfl

/-- The same graph, now with values in the literal transverse kernel. -/
def transverseGraph (G : NativeNormalizedCurveGraph γ t S) : ℝ → G.readout.ker :=
  G.remainder ∘ G.graph

theorem transverseGraph_smooth (G : NativeNormalizedCurveGraph γ t S) :
    ContDiffOn ℝ ∞ G.transverseGraph G.baseWindow :=
  G.remainder.contDiff.comp_contDiffOn G.graph_smooth

theorem coe_transverseGraph (G : NativeNormalizedCurveGraph γ t S)
    {b : ℝ} (hb : b ∈ G.baseWindow) : (G.transverseGraph b : E) = G.graph b := by
  change (G.remainder (G.graph b) : E) = G.graph b
  simp [G.graph_vertical b hb]

/-- In the actual centered readout coordinates, apply `(b,w) ↦ (b,w−ψ b)`. -/
def straighten (G : NativeNormalizedCurveGraph γ t S) (y : E) : ℝ × G.readout.ker :=
  let b := G.readout (y - γ t)
  (b, G.remainder (y - γ t) - G.transverseGraph b)

/-- Explicit inverse: first add back `ψ b`, then undo the centered splitting. -/
def unstraighten (G : NativeNormalizedCurveGraph γ t S) (z : ℝ × G.readout.ker) : E :=
  γ t + z.1 • fderiv ℝ γ t 1 + ((z.2 + G.transverseGraph z.1 : G.readout.ker) : E)

def straightenSource (G : NativeNormalizedCurveGraph γ t S) : Set E :=
  {y | G.readout (y - γ t) ∈ G.baseWindow}

def straightenTarget (G : NativeNormalizedCurveGraph γ t S) : Set (ℝ × G.readout.ker) :=
  Prod.fst ⁻¹' G.baseWindow

theorem readout_unstraighten (G : NativeNormalizedCurveGraph γ t S) (z : ℝ × G.readout.ker) :
    G.readout (G.unstraighten z - γ t) = z.1 := by
  have hz : G.readout ((z.2 + G.transverseGraph z.1 : G.readout.ker) : E) = 0 :=
    (z.2 + G.transverseGraph z.1 : G.readout.ker).2
  have h : G.unstraighten z - γ t =
      z.1 • fderiv ℝ γ t 1 + ((z.2 + G.transverseGraph z.1 : G.readout.ker) : E) := by
    unfold unstraighten
    abel
  rw [h, map_add, map_smul, G.readout_velocity, hz]
  simp

theorem unstraighten_straighten (G : NativeNormalizedCurveGraph γ t S) (y : E) :
    G.unstraighten (G.straighten y) = y := by
  unfold unstraighten straighten
  dsimp only
  rw [sub_add_cancel, coe_remainder]
  abel

theorem straighten_unstraighten (G : NativeNormalizedCurveGraph γ t S)
    (z : ℝ × G.readout.ker) : G.straighten (G.unstraighten z) = z := by
  apply Prod.ext
  · exact G.readout_unstraighten z
  · change G.remainder (G.unstraighten z - γ t) -
      G.transverseGraph (G.readout (G.unstraighten z - γ t)) = z.2
    rw [G.readout_unstraighten]
    have h : G.remainder (G.unstraighten z - γ t) = z.2 + G.transverseGraph z.1 := by
      apply Subtype.ext
      rw [coe_remainder, G.readout_unstraighten]
      unfold unstraighten
      abel
    rw [h, add_sub_cancel_right]

theorem straighten_smooth (G : NativeNormalizedCurveGraph γ t S) :
    ContDiffOn ℝ ∞ G.straighten G.straightenSource := by
  have ha : ContDiff ℝ ∞ (fun y : E => y - γ t) := contDiff_id.sub contDiff_const
  have hb : ContDiff ℝ ∞ (fun y : E => G.readout (y - γ t)) := G.readout.contDiff.comp ha
  have hw : ContDiff ℝ ∞ (fun y : E => G.remainder (y - γ t)) := G.remainder.contDiff.comp ha
  have hp := G.transverseGraph_smooth.comp hb.contDiffOn (fun _ hy => hy)
  exact hb.contDiffOn.prodMk (hw.contDiffOn.sub hp)

theorem unstraighten_smooth (G : NativeNormalizedCurveGraph γ t S) :
    ContDiffOn ℝ ∞ G.unstraighten G.straightenTarget := by
  have hb : ContDiff ℝ ∞ (fun z : ℝ × G.readout.ker => z.1 • fderiv ℝ γ t 1) :=
    contDiff_fst.smul_const _
  have hψ : ContDiffOn ℝ ∞ (G.transverseGraph ∘ Prod.fst) G.straightenTarget :=
    G.transverseGraph_smooth.comp contDiff_fst.contDiffOn (fun _ hz => hz)
  have hw : ContDiffOn ℝ ∞ (fun z : ℝ × G.readout.ker => z.2 + G.transverseGraph z.1)
      G.straightenTarget := contDiff_snd.contDiffOn.add hψ
  exact (contDiffOn_const.add hb.contDiffOn).add (G.readout.ker.subtypeL.contDiff.comp_contDiffOn hw)

/-- Genuine local coordinate change between open sets, not just a bijection
of the orbit graph itself. -/
def straightenChart (G : NativeNormalizedCurveGraph γ t S) :
    OpenPartialHomeomorph E (ℝ × G.readout.ker) where
  toPartialEquiv := {
    toFun := G.straighten
    invFun := G.unstraighten
    source := G.straightenSource
    target := G.straightenTarget
    map_source' := fun _ hy => hy
    map_target' := by intro z hz; change G.readout (G.unstraighten z - γ t) ∈ G.baseWindow
                      rw [G.readout_unstraighten]; exact hz
    left_inv' := fun y _ => G.unstraighten_straighten y
    right_inv' := fun z _ => G.straighten_unstraighten z
  }
  open_source := G.base_open.preimage (G.readout.continuous.comp (continuous_id.sub continuous_const))
  open_target := G.base_open.preimage continuous_fst
  continuousOn_toFun := G.straighten_smooth.continuousOn
  continuousOn_invFun := G.unstraighten_smooth.continuousOn

theorem unstraighten_horizontal (G : NativeNormalizedCurveGraph γ t S)
    {b : ℝ} (hb : b ∈ G.baseWindow) :
    G.unstraighten (b, 0) = γ t + b • fderiv ℝ γ t 1 + G.graph b := by
  simp [unstraighten, G.coe_transverseGraph hb]

theorem straighten_graph (G : NativeNormalizedCurveGraph γ t S)
    {b : ℝ} (hb : b ∈ G.baseWindow) :
    G.straighten (γ t + b • fderiv ℝ γ t 1 + G.graph b) = (b, 0) := by
  rw [← G.unstraighten_horizontal hb, G.straighten_unstraighten]

theorem graph_mem_straightenSource (G : NativeNormalizedCurveGraph γ t S)
    {b : ℝ} (hb : b ∈ G.baseWindow) :
    γ t + b • fderiv ℝ γ t 1 + G.graph b ∈ G.straightenSource := by
  rw [← G.unstraighten_horizontal hb]
  change G.readout (G.unstraighten (b, 0) - γ t) ∈ G.baseWindow
  rwa [G.readout_unstraighten]

end NativeNormalizedCurveGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable (P : ℝ) [AddAction (AddCircle P) M] [ContinuousVAdd (AddCircle P) M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

/-- The literal orbit in a genuine ambient open coordinate window is
precisely the horizontal coordinate slice. The new chart is the preferred
ambient chart followed by the explicit smooth shear, restricted to the
actual open neighborhood delivered by the graph theorem. -/
theorem actual_shortOrbit_straightened_ambient [FiniteDimensional ℝ E] (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (t : ℝ) :
    let c := shortCircleOrbitInRealChart P hP x t
    let γ := actualShortOrbitAmbientCoordinateCurve (E:=E) P hP x t
    ∃ (G : NativeNormalizedCurveGraph γ t (actualShortOrbitGraphParameterWindow (E:=E) P hP x t))
      (V : Set M) (hVo : IsOpen V),
      let e := ((chartAt E (c t)).trans G.straightenChart).restrOpen V hVo
      c t ∈ e.source ∧ e (c t) = (0, 0) ∧
      ContDiffOn ℝ ∞ (e ∘ (chartAt E (c t)).symm) ((chartAt E (c t)) '' e.source) ∧
      ContDiffOn ℝ ∞ ((chartAt E (c t)) ∘ e.symm) e.target ∧
      e '' (e.source ∩ actualPointOrbit P x) = (fun b : ℝ => (b, (0 : G.readout.ker))) '' G.baseWindow ∧
      e '' (e.source ∩ actualPointOrbit P x) = e.target ∩ {z | z.2 = 0} := by
  let c := shortCircleOrbitInRealChart P hP x t
  let γ := actualShortOrbitAmbientCoordinateCurve (E:=E) P hP x t
  obtain ⟨G, V, hVo, hctV, hVsub, hgraph⟩ :=
    actual_shortOrbit_nativeGraph_ambient_intersection (E:=E) P hP hA x t
  let e := ((chartAt E (c t)).trans G.straightenChart).restrOpen V hVo
  have hExt (y : M) : extChartAt IM (c t) y = chartAt E (c t) y := rfl
  have hcentre : chartAt E (c t) (c t) = γ t := rfl
  have he (y : M) : e y = G.straighten (chartAt E (c t) y) := rfl
  have hs : e.source =
      ((chartAt E (c t)).source ∩ (chartAt E (c t)) ⁻¹' G.straightenSource) ∩ V := rfl
  have hctS : c t ∈ e.source := by
    rw [hs]
    refine ⟨⟨hVsub hctV, ?_⟩, hctV⟩
    change G.readout (chartAt E (c t) (c t) - γ t) ∈ G.baseWindow
    simpa [hcentre] using G.base_center
  have he0 : e (c t) = (0, 0) := by
    rw [he, hcentre]
    simpa [G.graph_center] using G.straighten_graph G.base_center
  have hflat : e '' (e.source ∩ actualPointOrbit P x) =
      (fun b : ℝ => (b, (0 : G.readout.ker))) '' G.baseWindow := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyS, hyO⟩, rfl⟩
      have hyV : y ∈ V := (show y ∈ _ ∩ V from hyS).2
      have hyG : extChartAt IM (c t) y ∈
          (fun b : ℝ => γ t + b • fderiv ℝ γ t 1 + G.graph b) '' G.baseWindow := by
        rw [← hgraph]
        exact ⟨y, ⟨hyV, hyO⟩, rfl⟩
      obtain ⟨b, hb, hby⟩ := hyG
      rw [hExt] at hby
      exact ⟨b, hb, by rw [he, ← hby, G.straighten_graph hb]⟩
    · rintro ⟨b, hb, rfl⟩
      have hbG : γ t + b • fderiv ℝ γ t 1 + G.graph b ∈
          extChartAt IM (c t) '' (V ∩ actualPointOrbit P x) := by
        rw [hgraph]
        exact ⟨b, hb, rfl⟩
      obtain ⟨y, ⟨hyV, hyO⟩, hy⟩ := hbG
      rw [hExt] at hy
      have hyS : y ∈ e.source := by
        rw [hs]
        exact ⟨⟨hVsub hyV, by rw [mem_preimage, hy]; exact G.graph_mem_straightenSource hb⟩, hyV⟩
      exact ⟨y, ⟨hyS, hyO⟩, by rw [he, hy, G.straighten_graph hb]⟩
  have htarget : e.target ⊆ G.straightenTarget := by
    intro z hz
    have h := e.map_target hz
    have hz' : e (e.symm z) ∈ G.straightenTarget := by
      rw [he]
      have hh := (show e.symm z ∈ _ ∩ V from h).1.2
      change chartAt E (c t) (e.symm z) ∈ G.straightenSource at hh
      exact hh
    rwa [e.right_inv hz] at hz'
  have hin : (chartAt E (c t)) '' e.source ⊆ G.straightenSource := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hs] at hy
    exact hy.1.2
  have hfwd : ContDiffOn ℝ ∞ (e ∘ (chartAt E (c t)).symm) ((chartAt E (c t)) '' e.source) := by
    refine (G.straighten_smooth.mono hin).congr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hs] at hy
    change e ((chartAt E (c t)).symm (chartAt E (c t) y)) = G.straighten (chartAt E (c t) y)
    rw [(chartAt E (c t)).left_inv hy.1.1, he]
  have hinv : ContDiffOn ℝ ∞ ((chartAt E (c t)) ∘ e.symm) e.target := by
    refine (G.unstraighten_smooth.mono htarget).congr ?_
    intro z hz
    change chartAt E (c t) (e.symm z) = G.unstraighten z
    calc
      _ = G.unstraighten (G.straighten (chartAt E (c t) (e.symm z))) :=
        (G.unstraighten_straighten _).symm
      _ = G.unstraighten z := by rw [← he, e.right_inv hz]
  refine ⟨G, V, hVo, hctS, he0, hfwd, hinv, hflat, ?_⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.map_source hy.1, ?_⟩
    have hmem : e y ∈ e '' (e.source ∩ actualPointOrbit P x) := ⟨y, hy, rfl⟩
    rw [hflat] at hmem
    obtain ⟨b, _, hb⟩ := hmem
    exact (congrArg Prod.snd hb).symm
  · intro hz
    rw [hflat]
    refine ⟨z.1, htarget hz.1, ?_⟩
    exact Prod.ext rfl hz.2.symm

#print axioms NativeNormalizedCurveGraph.straightenChart
#print axioms NativeNormalizedCurveGraph.straighten_smooth
#print axioms NativeNormalizedCurveGraph.unstraighten_smooth
#print axioms actual_shortOrbit_straightened_ambient

end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
