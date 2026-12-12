import CannasHarness.Chapter30ActualRegularCoordinateTransport
import CannasHarness.Chapter30ActualRegularLevelSmoothLift
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Actual proper regular-band diffeomorphism for the book's original
moment level, with its canonical inherited topology and constructed
native atlas, onto the entire original open preimage. No principal
bundle, local freeness, isotropy, or given tubular map is involved. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

def actualNativeVectorDomainBall (Y : Type*) [NormedAddCommGroup Y] (r : ℝ) : Opens Y :=
  ⟨Metric.ball 0 r,Metric.isOpen_ball⟩

def actualNativeVectorMomentBand {M Y : Type*} [TopologicalSpace M] [PseudoMetricSpace Y]
    (μ : M→Y) (hμ : Continuous μ) (a : Y) (r : ℝ) : Opens M :=
  ⟨μ ⁻¹' Metric.ball a r,Metric.isOpen_ball.preimage hμ⟩

variable {D G E : Type} {M I : Type*} [Fintype I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Y" => I→ℝ
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Kmod" => ActualNativeRegularLevelModel E Y
local notation "IK" => 𝓘(ℝ,Kmod)
local notation "IP" => ModelWithCorners.prod IE IY
local notation "IZ" => ModelWithCorners.prod IK IY

/-- Assemble both actual directions. The inverse first component
really lands in the original level; its smoothness is in the
constructed native level atlas, not a supplied structure. -/
theorem actual_native_regular_band_diffeomorph_of_transport
    (ψ : SmoothAction D G E M) (μ : M→Y) (hμ : ContMDiff IE IY ∞ μ)
    (hInv : ∀ g p, μ (ψ.action g p)=μ p) (a : Y)
    (ha : a∈actualNativeRegularMomentValueSet (E:=E) μ)
    (P : ActualNativeOrderedBandTransport ψ μ a) :
    let hr : ∀ z : ActualNativeRegularLevel μ a,
      Surjective (nativeRegularLevelDerivative (E:=E) μ z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace μ hμ a hr
    ∃ e : Diffeomorph IZ IE (ActualNativeRegularLevel μ a × actualNativeVectorDomainBall Y P.radius)
        (actualNativeVectorMomentBand μ hμ.continuous a P.radius) ∞,
      (∀ z t, (e (z,t) : M)=P.forward ((z:M),(t:Y))) ∧
      (∀ z t, μ (e (z,t) : M)=a+(t:Y)) ∧
      (∀ p, ((e.symm p).2:Y)=μ (p:M)-a) ∧
      (∀ p, ((e.symm p).1:M)=P.backward ((p:M),μ (p:M)-a)) ∧
      (∀ z, (e (z,⟨0,Metric.mem_ball_self P.radius_pos⟩) : M)=(z:M)) ∧
      (∀ g (z : ActualNativeRegularLevel μ a) t, (e (⟨ψ.action g (z:M),(hInv g z).trans z.2⟩,t):M)=
        ψ.action g (e (z,t):M)) := by
  let Z := ActualNativeRegularLevel μ a
  let A := actualNativeVectorDomainBall Y P.radius
  let U := actualNativeVectorMomentBand μ hμ.continuous a P.radius
  let hr : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=E) μ z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace μ hμ a hr
  letI := actualNativeRegularLevel_isManifold μ hμ a hr
  have hi : ContMDiff IK IE ∞ (Subtype.val : Z→M) := actualNativeRegularLevel_inclusion_contMDiff μ hμ a hr
  have hOrig (z : Z) (t : A) : μ (P.forward ((z:M),(t:Y)))=a+(t:Y) := by
    have hz : dist (μ (z:M)) a<P.radius := by simpa only [z.2,dist_self] using P.radius_pos
    have ht : ‖(t:Y)‖<P.radius := by
      simpa only [dist_zero_right] using (show dist (t:Y) 0<P.radius from t.2)
    rw [P.forward_moment _ _ hz ht,z.2]
  let forward : Z×A→M := fun q => P.forward ((q.1:M),(q.2:Y))
  have hForwardS : ContMDiff IZ IE ∞ forward :=
    P.forward_smooth.comp ((hi.comp contMDiff_fst).prodMk
      (contMDiff_subtype_val.comp contMDiff_snd))
  have hForwardU (q : Z×A) : forward q∈U := by
    change dist (μ (P.forward ((q.1:M),(q.2:Y)))) a<P.radius
    rw [hOrig,dist_eq_norm,add_sub_cancel_left]
    simpa only [dist_zero_right] using (show dist (q.2:Y) 0<P.radius from q.2.2)
  let f : Z×A→U := fun q => ⟨forward q,hForwardU q⟩
  have hf : ContMDiff IZ IE ∞ f := (ContMDiff.subtypeVal_comp_iff U f).mp hForwardS
  have hv : ContMDiff IE IE ∞ (Subtype.val : U→M) := contMDiff_subtype_val
  let shift : U→Y := fun p => μ (p:M)-a
  have hShift : ContMDiff IE IY ∞ shift := (hμ.comp hv).sub contMDiff_const
  have hShiftA (p : U) : shift p∈A := by
    change dist (μ (p:M)-a) 0<P.radius
    rw [dist_zero_right,←dist_eq_norm]
    exact p.2
  let reverse : U→M := fun p => P.backward ((p:M),shift p)
  have hReverseS : ContMDiff IE IE ∞ reverse := P.backward_smooth.comp (hv.prodMk hShift)
  have hReverseZero (p : U) : μ (reverse p)=a := by
    have hp : dist (μ (p:M)) a<P.radius := p.2
    have hs : ‖shift p‖<P.radius := by
      simpa only [dist_zero_right] using (show dist (shift p) 0<P.radius from hShiftA p)
    change μ (P.backward ((p:M),shift p))=a
    rw [P.backward_moment _ _ hp hs]
    exact sub_sub_cancel _ _
  let g₀ : U→Z := fun p => ⟨reverse p,hReverseZero p⟩
  have hg₀ : ContMDiff IE IK ∞ g₀ :=
    actualNativeRegularLevel_lift_contMDiff μ hμ a hr IE reverse hReverseS hReverseZero
  let g₁ : U→A := fun p => ⟨shift p,hShiftA p⟩
  have hg₁ : ContMDiff IE IY ∞ g₁ := (ContMDiff.subtypeVal_comp_iff A g₁).mp hShift
  let g : U→Z×A := fun p => (g₀ p,g₁ p)
  have hg : ContMDiff IE IZ ∞ g := hg₀.prodMk hg₁
  have hsf (q : Z×A) : shift (f q)=(q.2:Y) := by
    change μ (P.forward ((q.1:M),(q.2:Y)))-a=(q.2:Y)
    rw [hOrig,add_sub_cancel_left]
  have hgf (q : Z×A) : g (f q)=q := by
    apply Prod.ext
    · apply Subtype.ext
      change P.backward (P.forward ((q.1:M),(q.2:Y)),shift (f q))=(q.1:M)
      rw [hsf,P.backward_forward]
    · exact Subtype.ext (hsf q)
  have hfg (p : U) : f (g p)=p := by
    apply Subtype.ext
    exact P.forward_backward (p:M) (shift p)
  let e : Diffeomorph IZ IE (Z×A) U ∞ :=
    {toEquiv := ⟨f,g,hgf,hfg⟩
     contMDiff_toFun := hf
     contMDiff_invFun := hg}
  exact ⟨e,fun _ _ => rfl,hOrig,fun _ => rfl,fun _ => rfl,
    fun z => P.forward_zero z,
    fun k z t => P.forward_equivariant k z t⟩

variable [CompleteSpace E] [T2Space M]
  [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Properness and the original actual regular-value condition suffice:
the whole original small open band is equivariantly diffeomorphic
to the actual level times a ball in the given moment coordinates. -/
theorem actual_proper_equivariant_native_regular_moment_band_diffeomorph
    (ψ : SmoothAction D G E M) (μ : M→Y) (hμ : ContMDiff IE IY ∞ μ)
    (hProper : IsProperMap μ) (hInv : ∀ g p, μ (ψ.action g p)=μ p) (a : Y)
    (ha : a∈actualNativeRegularMomentValueSet (E:=E) μ) :
    let hr : ∀ z : ActualNativeRegularLevel μ a,
      Surjective (nativeRegularLevelDerivative (E:=E) μ z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace μ hμ a hr
    ∃ (r : ℝ) (hrp : 0<r)
      (e : Diffeomorph IZ IE (ActualNativeRegularLevel μ a × actualNativeVectorDomainBall Y r)
        (actualNativeVectorMomentBand μ hμ.continuous a r) ∞),
      (∀ z t, μ (e (z,t):M)=a+(t:Y)) ∧
      (∀ p, ((e.symm p).2:Y)=μ (p:M)-a) ∧
      (∀ z, (e (z,⟨0,Metric.mem_ball_self hrp⟩):M)=(z:M)) ∧
      (∀ g (z : ActualNativeRegularLevel μ a) t, (e (⟨ψ.action g (z:M),(hInv g z).trans z.2⟩,t):M)=
        ψ.action g (e (z,t):M)) := by
  obtain ⟨P⟩ := actual_proper_regular_coordinate_transport ψ μ hμ hProper hInv a ha
  obtain ⟨e,_hf,hClock,hBack,_hb,hZero,hEqui⟩ :=
    actual_native_regular_band_diffeomorph_of_transport ψ μ hμ hInv a ha P
  exact ⟨P.radius,P.radius_pos,e,hClock,hBack,hZero,hEqui⟩

#print axioms actual_native_regular_band_diffeomorph_of_transport
#print axioms actual_proper_equivariant_native_regular_moment_band_diffeomorph
end CannasHarness.Smooth.Ch30BookCircle
