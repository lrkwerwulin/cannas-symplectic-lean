import CannasHarness.Chapter11HoferNativeFiniteHalfCylinderTails
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! A given exact limit in the real native tangent bundle, together
with vanishing actual horizontal slice integrals, forces the limit
to be Reeb-tangent. Neither convergence nor nonconstant speed is
inferred from finite energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter Function MeasureTheory Manifold
namespace CannasHarness.Smooth.Ch11HoferSliceLimit
open Ch11HoferEnergy Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Fatou on the true interval slice and continuity on the whole
closed interval turn vanishing integral mass into pointwise zero. -/
theorem actual_late_slice_continuous_limit_eq_zero
    (F : ℕ→ℝ→ℝ≥0∞) (g : ℝ→ℝ≥0∞) (hF : ∀ n, Measurable (F n))
    (hg : Continuous g)
    (hlim : ∀ t∈Ioc (0:ℝ) 1, Tendsto (fun n=>F n t) atTop (𝓝 (g t)))
    (hMass : Tendsto (fun n=>∫⁻ t in Ioc (0:ℝ) 1, F n t) atTop (𝓝 0)) :
    ∀ t∈Icc (0:ℝ) 1, g t=0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  have hEq :
      (fun t=>liminf (fun n=>F n t) atTop) =ᵐ[μ] g :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (fun t ht=>(hlim t ht).liminf_eq))
  have hZero : (∫⁻ t, g t ∂μ)=0 := by
    apply le_antisymm ?_ (by positivity)
    calc
      _ = ∫⁻ t, liminf (fun n=>F n t) atTop ∂μ := (lintegral_congr_ae hEq).symm
      _ ≤ liminf (fun n=>∫⁻ t, F n t ∂μ) atTop := lintegral_liminf_le hF
      _ = _ := hMass.liminf_eq
  have hInner : Ioo (0:ℝ) 1⊆{t : ℝ | g t=0} := by
    intro t ht
    by_contra hn
    obtain ⟨r,hr0,hr⟩ := exists_between (pos_iff_ne_zero.mpr hn)
    have hPre : g ⁻¹' Ioi r∈𝓝 t := hg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hr)
    obtain ⟨e,he,hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_Ioo.mem_nhds ht) hPre)
    let B := Metric.ball t e
    have hVol : 0 < (volume : Measure ℝ) B :=
      Metric.isOpen_ball.measure_pos _ ⟨t,Metric.mem_ball_self he⟩
    have hB (x : ℝ) (hx : x∈B) : x∈Ioc (0:ℝ) 1 ∧ r<g x := by
      have h := hBall hx
      exact ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩
    have hMassB : (∫⁻ _ in B, r ∂(volume : Measure ℝ)) ≤ ∫⁻ x in B, g x :=
      setLIntegral_mono' Metric.isOpen_ball.measurableSet (fun x hx=>(hB x hx).2.le)
    rw [setLIntegral_const] at hMassB
    have hLe := hMassB.trans (lintegral_mono_set (f:=g) (fun x hx=>(hB x hx).1))
    have hp : (0:ℝ≥0∞)<r*(volume : Measure ℝ) B := ENNReal.mul_pos hr0.ne' hVol.ne'
    exact (not_le_of_gt hp) (hLe.trans_eq hZero)
  have h := closure_minimal hInner (isClosed_eq hg continuous_const)
  rw [closure_Ioo (show (0:ℝ)≠1 by norm_num)] at h
  exact fun t ht=>h ht

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Actual native velocity at time t of an original manifold curve. -/
def nativeCurveUnitVelocity (γ : ℝ→M) (t : ℝ) : TangentBundle IE M :=
  ⟨γ t,mfderiv IR IE γ t (1:ℝ)⟩

/-- t-direction of a true given plane map, read in the genuine
native tangent bundle, without a global chart/trivialization. -/
def nativeSliceUnitVelocity (u : P→M) (s t : ℝ) : TangentBundle IE M :=
  ⟨u (s,t),mfderiv IP IE u (s,t) domainT⟩

theorem nativeCurveUnitVelocity_continuous (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ) :
    Continuous (nativeCurveUnitVelocity (E:=E) γ) := by
  let sec : ℝ→TangentBundle IR ℝ := fun t=>⟨t,(1:ℝ)⟩
  let xy : ℝ→ModelProd ℝ ℝ := fun t=>(t,(1:ℝ))
  have hxy : Continuous xy := continuous_id.prodMk continuous_const
  have hsec : sec=(tangentBundleModelSpaceHomeomorph IR).symm∘xy := by
    funext t
    rfl
  have hs : Continuous sec := by
    rw [hsec]
    exact (tangentBundleModelSpaceHomeomorph IR).symm.continuous.comp hxy
  have hF : nativeCurveUnitVelocity (E:=E) γ = tangentMap IR IE γ∘sec := by
    funext t
    rfl
  rw [hF]
  exact (hγ.continuous_tangentMap le_rfl).comp hs

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual vertical derivative is the native derivative of
the literal t-slice, not given as an independent velocity. -/
theorem nativeSliceUnitVelocity_eq_curve (u : P→M)
    (hu : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane)
    (s : ℝ) (hs : 0<s) (t : ℝ) :
    nativeSliceUnitVelocity (E:=E) u s t=nativeCurveUnitVelocity (E:=E) (fun q : ℝ=>u (s,q)) t := by
  let l : ℝ→P := fun q=>(s,q)
  let L : ℝ→L[ℝ]ℝ := 1
  let Dl : ℝ→L[ℝ]P := mfderiv IR IP l t
  let Du : P→L[ℝ]E := mfderiv IP IE u (s,t)
  let D : ℝ→L[ℝ]E := mfderiv IR IE (u∘l) t
  have hel : HasDerivAt l domainT t := (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hDl : Dl=L.smulRight domainT := hel.hasFDerivAt.hasMFDerivAt.mfderiv
  have hx : (s,t)∈hoferOpenHalfPlane := ⟨hs,mem_univ _⟩
  have hU := (hu _ hx).contMDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hx)
  have hD : D=Du.comp Dl := mfderiv_comp t (hU.mdifferentiableAt (by simp))
    hel.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have he : D 1=Du domainT := by
    rw [hD,hDl,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      show L 1=1 from rfl,one_smul]
  exact congrArg (fun v : E=>(⟨u (s,t),v⟩ : TangentBundle IE M)) he.symm

/-- The actual vertical-horizontal quadratic density on the native
target tangent bundle. Continuity of this contact data is an
explicit hypothesis of the limit theorem. -/
def nativeVerticalHorizontalQuadratic (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→E) (z : TangentBundle IE M) : ℝ :=
  let p := z.proj
  let w := reebProjection α R p z.2
  Form.eval₂ (Form.exteriorDerivative α) p w (J p w)

private theorem alt_pair_swap_neg (B : E [⋀^Fin 2]→L[ℝ]ℝ) (v w : E) :
    B ![v,w]=B ![w,-v] := by
  have htuple : (![w,v] : Fin 2→E) ∘ Equiv.swap 0 1 = ![v,w] := by
    funext i
    fin_cases i <;> rfl
  have h := B.toAlternatingMap.map_swap (![w,v] : Fin 2→E) (show (0:Fin 2)≠1 by decide)
  change B ((![w,v] : Fin 2→E) ∘ Equiv.swap 0 1)=-B ![w,v] at h
  rw [htuple] at h
  have hNeg : B ![w,-v]=-B ![w,v] := by
    change B.curryLeft w ![-v]=-B.curryLeft w ![v]
    let A : E→L[ℝ]ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0:Fin 1)).symm
      (B.curryLeft w)
    have hA (u : E) : A u=B.curryLeft w ![u] := by
      change B.curryLeft w (fun _=>u)=B.curryLeft w ![u]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [←hA (-v),←hA v,map_neg]
  exact h.trans hNeg.symm

/-- The CR horizontal equation and J²=-1 on the actual contact
kernel identify the horizontal s-density with the t-velocity
quadratic density on the genuine tangent bundle. -/
theorem actual_halfStrip_horizontal_density_eq_vertical_quadratic
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (s : ℝ) (hs : 0<s) (t : ℝ) :
    nativeHalfHorizontalDensity α R J F.u (s,t) =
      nativeVerticalHorizontalQuadratic α R J (nativeSliceUnitVelocity F.u s t) := by
  let z : P := (s,t)
  let p := F.u z
  let v := reebProjection α R p (mfderiv IP IE F.u z domainS)
  let w := reebProjection α R p (mfderiv IP IE F.u z domainT)
  let B : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α p
  have hz : z∈hoferOpenHalfPlane := ⟨hs,mem_univ _⟩
  have hw : w=J p v := (F.equations z hz).horizontal_t
  have hv : Form.eval₁ α p v=0 := reebProjection_in_contact_plane α R hR _ _
  have hNeg : J p w=-v := (congrArg (J p) hw).trans (hJ2 p v hv)
  change B ![v,J p v]=B ![w,J p w]
  rw [← hw,hNeg]
  exact alt_pair_swap_neg B v w

/-- Actual coefficient of the Reeb line in the given loop velocity. -/
def nativeCurveLongitudinalSpeed (α : Form E M 1) (γ : ℝ→M) (t : ℝ) : ℝ :=
  Form.eval₁ α (γ t) (mfderiv IR IE γ t (1:ℝ))

/-- For the given native C¹ slice limit, the already vanishing
horizontal real slice energy kills the genuine projected velocity
everywhere on the closed segment. Strict horizontal positivity
is required, and continuity of the target quadratic is explicit. -/
theorem actual_zero_horizontal_slice_limit_reeb_tangent
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (s : ℕ→ℝ) (hs : ∀ n, 0<s n)
    (hZero : Tendsto (fun n=>nativeHalfSliceIntegral (nativeHalfHorizontalDensity α R J F.u)
      (s n)) atTop (𝓝 0))
    (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ)
    (hLim : ∀ t∈Icc (0:ℝ) 1, Tendsto (fun n=>nativeSliceUnitVelocity (E:=E) F.u (s n) t)
      atTop (𝓝 (nativeCurveUnitVelocity (E:=E) γ t))) :
    ∀ t∈Icc (0:ℝ) 1, (show ℝ→L[ℝ]E from mfderiv IR IE γ t) (1:ℝ)=
      nativeCurveLongitudinalSpeed α γ t • (show E from R.atPoint (γ t)) := by
  let Q := nativeVerticalHorizontalQuadratic α R J
  let G := nativeHalfHorizontalDensity α R J F.u
  let mass (n : ℕ) (t : ℝ) := ENNReal.ofReal (G (s n,t))
  let L (t : ℝ) := ENNReal.ofReal (Q (nativeCurveUnitVelocity (E:=E) γ t))
  have hHCont : ContinuousOn G hoferOpenHalfPlane := by
    intro z hz
    have hc : ContinuousWithinAt (actualHoferDensity α F.u F.a unitHoferCutoff.toFun)
        hoferOpenHalfPlane z :=
      (actual_hofer_density_continuousAt α hα F.u hoferOpenHalfPlane_isOpen
      F.smooth_u F.a unitHoferCutoff.toFun z hz
      ((F.smooth_a z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz))
      unitHoferCutoff.smooth.contDiffAt).continuousWithinAt
    exact hc.congr (fun w hw=>actual_halfStrip_horizontal_eq_unit_cutoff α hα R hR J F w hw)
      (actual_halfStrip_horizontal_eq_unit_cutoff α hα R hR J F z hz)
  have hM (n : ℕ) : Measurable (mass n) :=
    (ENNReal.continuous_ofReal.comp (hHCont.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _=>⟨hs n,mem_univ _⟩))).measurable
  have hLc : Continuous L :=
    ENNReal.continuous_ofReal.comp (hQ.comp (nativeCurveUnitVelocity_continuous γ hγ))
  have hML (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) : Tendsto (fun n=>mass n t) atTop (𝓝 (L t)) := by
    have h := (ENNReal.continuous_ofReal.comp hQ).continuousAt.tendsto.comp
      (hLim t (Ioc_subset_Icc_self ht))
    exact h.congr' (Eventually.of_forall (fun n=>
      congrArg ENNReal.ofReal (actual_halfStrip_horizontal_density_eq_vertical_quadratic
        α R hR J F hJ2 (s n) (hs n) t).symm))
  have hL0 := actual_late_slice_continuous_limit_eq_zero mass L hM hLc hML hZero
  intro t ht
  let v : E := mfderiv IR IE γ t (1:ℝ)
  let p := γ t
  let w := reebProjection α R p v
  have hEmpty : w=0 := by
    by_contra hn
    have hPow := hPos p w (reebProjection_in_contact_plane α R hR p v) hn
    exact (ENNReal.ofReal_pos.mpr hPow).ne' (hL0 t ht)
  have he := (reebProjection_apply α R p v).symm.trans hEmpty
  exact sub_eq_zero.mp he

#print axioms actual_late_slice_continuous_limit_eq_zero
#print axioms nativeCurveUnitVelocity_continuous
#print axioms nativeSliceUnitVelocity_eq_curve
#print axioms actual_halfStrip_horizontal_density_eq_vertical_quadratic
#print axioms actual_zero_horizontal_slice_limit_reeb_tangent
end CannasHarness.Smooth.Ch11HoferSliceLimit
