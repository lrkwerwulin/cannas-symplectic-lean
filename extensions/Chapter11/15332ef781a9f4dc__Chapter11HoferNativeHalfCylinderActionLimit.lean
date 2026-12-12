import CannasHarness.Chapter11HoferNativeOpenHalfStripStokes

/-! True weighted flux and unweighted α-action limits along a given
finite-energy positive half-cylinder. No limit in the target
manifold and no positivity of the limiting signed action is assumed
or inferred. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

private theorem lintegral_split_positive_strip_tail (g : P→ℝ≥0∞)
    (r s : ℝ) (hrs : r≤s) :
    (∫⁻ z in halfStripTail r, g z ∂(volume.prod volume)) =
      (∫⁻ z in (Ioc r s ×ˢ Ioc (0:ℝ) 1), g z ∂(volume.prod volume)) +
      ∫⁻ z in halfStripTail s, g z ∂(volume.prod volume) := by
  let W := Ioc r s ×ˢ Ioc (0:ℝ) 1
  have hUnion : W ∪ halfStripTail s = halfStripTail r := by
    ext z
    constructor
    · rintro (h | h)
      · exact ⟨h.1.1,h.2⟩
      · exact ⟨hrs.trans_lt h.1,h.2⟩
    · intro h
      by_cases hz : z.1≤s
      · exact Or.inl ⟨⟨h.1,hz⟩,h.2⟩
      · exact Or.inr ⟨lt_of_not_ge hz,h.2⟩
  have hDis : Disjoint W (halfStripTail s) := Set.disjoint_left.mpr
    (fun _ h₁ h₂=>(not_lt_of_ge h₁.1.2) h₂.1)
  rw [←hUnion,lintegral_union (halfStripTail_measurable s) hDis]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

private theorem actual_halfStrip_cutoff_on_window_integrable
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (c : AdmissibleHoferCutoff) (r s : ℝ) (hr : 0<r) :
    IntegrableOn (actualHoferDensity α F.u F.a c.toFun)
      (Ioc r s ×ˢ Ioc (0:ℝ) 1) ((volume : Measure ℝ).prod volume) := by
  have hc : ContinuousOn (actualHoferDensity α F.u F.a c.toFun) hoferOpenHalfPlane := by
    intro z hz
    exact (actual_hofer_density_continuousAt α hα F.u hoferOpenHalfPlane_isOpen F.smooth_u
      F.a c.toFun z hz ((F.smooth_a z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz))
      c.smooth.contDiffAt).continuousWithinAt
  have hSub : Icc r s ×ˢ Icc (0:ℝ) 1 ⊆ hoferOpenHalfPlane :=
    fun z hz=>⟨hr.trans_le hz.1.1,mem_univ z.2⟩
  exact ((hc.mono hSub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

def nativeHalfCutoffTailMass (α : Form E M 1) (u : P→M) (a : P→ℝ)
    (c : AdmissibleHoferCutoff) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in halfStripTail s, ENNReal.ofReal (actualHoferDensity α u a c.toFun z) ∂(volume.prod volume)

/-- The signed cutoff flux tends to a finite real number; the exact
deficit from this limit at every positive slice is the actual tail
area. This is for each fixed admissible cutoff, not uniform in it. -/
theorem actual_finite_hofer_halfStrip_cutoff_flux_limit
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (c : AdmissibleHoferCutoff)
    (huSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hcSeam : ∀ s>0,c.toFun (F.a (s,1))=c.toFun (F.a (s,0)))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞)) :
    ∃ L : ℝ, Tendsto (nativeCutoffEndFlux α F.u F.a c.toFun) atTop (𝓝 L) ∧
      (∀ r>0, L=nativeCutoffEndFlux α F.u F.a c.toFun r +
        (nativeHalfCutoffTailMass α F.u F.a c r).toReal) ∧
      MonotoneOn (nativeCutoffEndFlux α F.u F.a c.toFun) (Ioi (0:ℝ)) := by
  let A := nativeCutoffEndFlux α F.u F.a c.toFun
  let mass := nativeHalfCutoffTailMass α F.u F.a c
  let D := actualHoferDensity α F.u F.a c.toFun
  have hT := actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F c hE
  have hFin : mass 0<(∞ : ℝ≥0∞) := hT.2.1
  have hLim : Tendsto mass atTop (𝓝 0) := hT.2.2.2.1
  have hFinite (r : ℝ) (hr : 0≤r) : mass r<(∞ : ℝ≥0∞) :=
    (lintegral_mono_set (halfStripTail_subset_band hr)).trans_lt hFin
  have hSt (r s : ℝ) (hr : 0<r) (hrs : r≤s) :
      A s-A r=(∫⁻ z in (Ioc r s ×ˢ Ioc (0:ℝ) 1), ENNReal.ofReal (D z) ∂(volume.prod volume)).toReal := by
    let W := Ioc r s ×ˢ Ioc (0:ℝ) 1
    have hI := actual_halfStrip_cutoff_on_window_integrable α hα R J F c r s hr
    have hN : 0≤ᵐ[((volume : Measure ℝ).prod volume).restrict W] D :=
      (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (Eventually.of_forall (fun z hz=>
          (actual_halfStrip_horizontal_and_cutoff_nonnegative α hα R hR J F hJ c z
            ⟨hr.trans hz.1.1,mem_univ _⟩).2))
    have hB := actual_hofer_open_cutoff_strip_boundary_flux α hα F.u F.smooth_u F.a F.smooth_a
      c.toFun c.smooth huSeam hcSeam r s hr hrs
    exact hB.symm.trans (integral_eq_lintegral_of_nonneg_ae hN hI.aestronglyMeasurable)
  have hId (r s : ℝ) (hr : 0<r) (hrs : r≤s) : A r+(mass r).toReal=A s+(mass s).toReal := by
    let W := Ioc r s ×ˢ Ioc (0:ℝ) 1
    let mW := ∫⁻ z in W, ENNReal.ofReal (D z) ∂(volume.prod volume)
    have hsplit : mass r=mW+mass s :=
      lintegral_split_positive_strip_tail (fun z=>ENNReal.ofReal (D z)) r s hrs
    have hWF : mW<(∞ : ℝ≥0∞) :=
      (lintegral_mono_set (show W⊆halfStripTail r from fun _ hz=>⟨hz.1.1,hz.2⟩)).trans_lt
        (hFinite r hr.le)
    have hsum : (mass r).toReal = mW.toReal+(mass s).toReal := by
      rw [hsplit,ENNReal.toReal_add hWF.ne (hFinite s (hr.le.trans hrs)).ne]
    have hv : A s-A r=mW.toReal := hSt r s hr hrs
    linarith
  have hL (r : ℝ) (hr : 0<r) : Tendsto A atTop (𝓝 (A r+(mass r).toReal)) := by
    have hd : Tendsto (fun s=>(mass s).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLim
    have ht : Tendsto (fun s=>A r+(mass r).toReal-(mass s).toReal) atTop
        (𝓝 (A r+(mass r).toReal)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x:=A r+(mass r).toReal)).sub hd
    apply ht.congr'
    filter_upwards [eventually_ge_atTop r] with s hs
    have h := hId r s hr hs
    linarith
  refine ⟨A 1+(mass 1).toReal,hL 1 zero_lt_one,?_,?_⟩
  · intro r hr
    exact tendsto_nhds_unique (hL 1 zero_lt_one) (hL r hr)
  · intro r hr s _ hrs
    have h := hSt r s hr hrs
    exact sub_nonneg.mp (h.trans_ge ENNReal.toReal_nonneg)

/-- The signed action of the literal t-slice, using its true
native tangent rather than a supplied scalar action. -/
def nativeHalfSliceAction (α : Form E M 1) (u : P→M) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, Form.eval₁ α (u (s,t)) (mfderiv IP IE u (s,t) domainT)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeHalfSliceAction_eq_unitFlux
    (α : Form E M 1) (u : P→M) (a : P→ℝ) :
    nativeHalfSliceAction α u=nativeCutoffEndFlux α u a unitHoferCutoff.toFun := by
  funext s
  refine intervalIntegral.integral_congr (fun t _=>?_ )
  rw [actual_cutoff_plane_coefficient_eval]
  simp [unitHoferCutoff]

/-- The exact contact action has a finite monotone limit with genuine
horizontal energy as its deficit. Every actual positive slice
action gives the same positive lower bound on that limiting value.
A seam for the longitudinal real coordinate is not needed here. -/
theorem actual_finite_hofer_halfStrip_action_limit
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (huSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞)) :
    ∃ L : ℝ, Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      (∀ r>0, L=nativeHalfSliceAction α F.u r +
        (∫⁻ z in halfStripTail r, ENNReal.ofReal (nativeHalfHorizontalDensity α R J F.u z)
          ∂(volume.prod volume)).toReal) ∧
      MonotoneOn (nativeHalfSliceAction α F.u) (Ioi (0:ℝ)) ∧
      (∀ r>0, nativeHalfSliceAction α F.u r≤L) := by
  obtain ⟨L,hL,hMass,hMon⟩ := actual_finite_hofer_halfStrip_cutoff_flux_limit
    α hα R hR J F hJ unitHoferCutoff huSeam (fun _ _=>rfl) hE
  rw [←nativeHalfSliceAction_eq_unitFlux α F.u F.a] at hL hMass hMon
  refine ⟨L,hL,?_,hMon,?_⟩
  · intro r hr
    have hEq : nativeHalfCutoffTailMass α F.u F.a unitHoferCutoff r =
        ∫⁻ z in halfStripTail r, ENNReal.ofReal (nativeHalfHorizontalDensity α R J F.u z)
          ∂(volume.prod volume) := by
      refine setLIntegral_congr_fun (halfStripTail_measurable r) (fun z hz=>?_ )
      exact congrArg ENNReal.ofReal ((actual_halfStrip_horizontal_eq_unit_cutoff α hα R hR J F z
        (halfStripTail_subset_hoferOpenHalfPlane hr.le hz)).symm)
    rw [hMass r hr,hEq]
  · intro r hr
    rw [hMass r hr]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg

#print axioms actual_finite_hofer_halfStrip_cutoff_flux_limit
#print axioms nativeHalfSliceAction_eq_unitFlux
#print axioms actual_finite_hofer_halfStrip_action_limit
end CannasHarness.Smooth.Ch11HoferEnergy
