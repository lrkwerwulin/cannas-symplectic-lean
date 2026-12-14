import CannasHarness.Chapter23ActualCircleSameCoordinateCharts

/-! Put the earlier actual circle-coordinate construction and actual
quotient projection in the exact same pointwise tangent pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000
noncomputable section
open Function Filter Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Ch23CircleSameChartPullback
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleFourCoordinateReduction
  Ch23CircleFourNativeTangent Ch23CircleSameCoordinateCharts

variable (μ : Amb → ℝ) (flow : ℝ × Amb → Amb) (s : Eta → Amb) (u p : Amb)
  (hp : μ p = 0) (h : AdaptedLocalResult flow s μ u p)

local notation "I₄" => 𝓘(ℝ,V 4)
local notation "I₃" => 𝓘(ℝ,V 3)
local notation "I₂" => 𝓘(ℝ,V 2)
local notation "IA" => 𝓘(ℝ,Amb)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Restrict only the source/target neighborhoods of the actual chart
to obtain native first differentiability in both directions. The
underlying functions of the actual chart are unchanged. -/
theorem exists_native_regular_ambient_chart :
    ∃ a : OpenPartialHomeomorph (V 4) Amb, 0 ∈ a.source ∧ a.MDifferentiable I₄ IA ∧
      (∀ z, a z = ambientInverseRaw μ flow s u p h z) ∧
      (∀ x, a.symm x = (ambientInverseRaw μ flow s u p h).symm x) := by
  let a₀ := ambientInverseRaw μ flow s u p h
  have hh₁ : ContDiffAt ℝ ∞ (a₀ : V 4 → Amb) 0 := by
    have ha : ContDiffAt ℝ ∞ h.c.symm (ambientReindex 0) := by
      simpa only [map_zero] using h.smooth_inverse_here
    exact ha.comp 0 ambientReindex.contDiff.contDiffAt
  have hh₂ : ContDiffAt ℝ ∞ (a₀.symm : Amb → V 4) p :=
    ambientReindex.symm.contDiff.contDiffAt.comp p h.smooth_here
  obtain ⟨D,hD,hDz,hhD⟩ := (hh₁.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn' le_rfl (by simp)
  obtain ⟨E,hE,hEp,hhE⟩ := (hh₂.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn' le_rfl (by simp)
  have hd : ContDiffOn ℝ 1 (a₀ : V 4 → Amb) D := by simpa using hhD
  have he : ContDiffOn ℝ 1 (a₀.symm : Amb → V 4) E := by simpa using hhE
  have hAZ : a₀ 0 = p := ambient_raw_zero μ flow s u p h
  let W := D ∩ (a₀.source ∩ a₀ ⁻¹' E)
  have hw : IsOpen W := hD.inter (a₀.isOpen_inter_preimage hE)
  let a := a₀.restrOpen W hw
  have ha : 0 ∈ a.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨ambient_raw_zero_mem μ flow s u p h, hDz, ambient_raw_zero_mem μ flow s u p h,
      by change a₀ 0 ∈ E; rw [hAZ]; exact hEp⟩
  refine ⟨a,ha,⟨?_,?_⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  · intro x hx
    have hxD : x ∈ D := (show x ∈ a₀.source ∩ W from hx).2.1
    exact (((hd.differentiableOn (by simp)) x hxD).differentiableAt
      (hD.mem_nhds hxD)).mdifferentiableAt.mdifferentiableWithinAt
  · intro x hx
    have hxW : a.symm x ∈ W := (show a.symm x ∈ a₀.source ∩ W from a.map_target hx).2
    have hxE : x ∈ E := by
      have hh : a₀ (a.symm x) ∈ E := hxW.2.2
      exact (a.right_inv hx) ▸ hh
    exact (((he.differentiableOn (by simp)) x hxE).differentiableAt
      (hE.mem_nhds hxE)).mdifferentiableAt.mdifferentiableWithinAt

variable {G L F : Type} [Group G] [MulAction G (ZeroFiber μ)]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace L (ZeroFiber μ)] [ChartedSpace F (ActualQuotient (G := G) μ)]

local notation "IL" => 𝓘(ℝ,L)
local notation "IQ" => 𝓘(ℝ,F)
private def centerPoint (μ : Amb → ℝ) (p : Amb) (hp : μ p = 0) : ZeroFiber μ := ⟨p,hp⟩

local notation "P₀" => (centerPoint μ p hp)
local notation "Qmap" => (q (G := G) μ)
local notation "B₀" => (zeroChart μ flow s u p hp h)
local notation "A₀" => (ambientInverseRaw μ flow s u p h)

variable (γ : ℝ → G) (s₀ : Eta → ZeroFiber μ)
  (κ : OpenPartialHomeomorph (ActualQuotient (G := G) μ) Eta)
  (hs : s 0 = p)
  (hκs : ∀ᶠ y : Eta in 𝓝 0,
    q (G := G) μ (s₀ y) ∈ κ.source ∧ κ (q (G := G) μ (s₀ y)) = y)
  (hAct : (fun z : ℝ × Eta ↦ ((γ z.1 • s₀ z.2 : ZeroFiber μ)).val)
    =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2))
  (hb₁ : (zeroChart μ flow s u p hp h).MDifferentiable 𝓘(ℝ,L) 𝓘(ℝ,V 3))
  (hc₁ : κ.MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,V 2))

local notation "OldAdapted" => NativeAdaptedCircleFourAt (E := Amb) (L := L) (F := F) μ Qmap P₀

include γ s₀ hs hκs hAct hb₁ hc₁ in
/-- Actual compatibility of the named old tangent setup with the
newly constructed ambient/level charts and supplied original κ.
Native differentiability of the named level chart and the original
quotient chart is explicitly required relative to the original atlases. -/
theorem exists_assembled_original_adapted_charts :
    ∃ a : OldAdapted, (∀ z, a.a z = A₀ z) ∧ a.b = B₀ ∧ a.c = κ ∧
      a.orbit = (fun t : ℝ ↦ flow (t,p)) := by
  obtain ⟨a,ha0,ha₁,ha,_⟩ := exists_native_regular_ambient_chart μ flow s u p h
  have hb0 : P₀ ∈ (B₀).source := zeroChart_center_mem μ flow s u p hp h
  have hbase : includeZero (B₀ P₀) = 0 := by
    change includeZero (zeroChart μ flow s u p hp h ⟨p,hp⟩) = 0
    rw [zeroChart_center μ flow s u p hp h,map_zero]
  have hη := actual_eta_is_original_quotient_coordinate μ flow s u p hp h γ s₀ κ hκs hAct
  have hc0 : Qmap P₀ ∈ κ.source := (hη.self_of_nhds).1
  have hincl : (Subtype.val : ZeroFiber μ → Amb) =ᶠ[𝓝 P₀]
      (a : V 4 → Amb) ∘ (includeZero : V 3 → V 4) ∘ (B₀ : ZeroFiber μ → V 3) := by
    filter_upwards [(B₀).open_source.mem_nhds hb0] with x hx
    change x.val = a (includeZero (B₀ x))
    exact (ha _).trans (zeroChart_inclusion μ flow s u p hp h hx) |>.symm
  have hproj : (κ : ActualQuotient (G := G) μ → Eta) ∘ Qmap =ᶠ[𝓝 P₀]
      (projectEta : V 3 → Eta) ∘ (B₀ : ZeroFiber μ → V 3) := by
    filter_upwards [hη] with x hx
    change κ (Qmap x) = projectEta (B₀ x)
    rw [zeroChart_transverse μ flow s u p hp h x]
    exact hx.2.symm
  have hm : μ ∘ (a : V 4 → Amb) =ᶠ[𝓝 (includeZero (B₀ P₀))] (momentCoord : V 4 → ℝ) := by
    rw [hbase]
    filter_upwards [(A₀).open_source.mem_nhds (ambient_raw_zero_mem μ flow s u p h)] with z hz
    have ht : ambientReindex z ∈ h.c.target := hz
    change μ (a z) = z 1
    rw [ha,ambient_raw_apply]
    have hsrc := h.c.map_target ht
    have hev : (h.c (h.c.symm (ambientReindex z))).2.1 = z 1 :=
      (congrArg (fun v : Params ↦ v.2.1) (h.c.right_inv ht)).trans (reindex_moment z)
    exact (h.moment_here _ hsrc).symm.trans hev
  have hθ := (actual_theta_is_orbit_axis flow s μ p u h hs).2
  have horbit : (fun t : ℝ ↦ flow (t,p)) =ᶠ[𝓝 0] (a : V 4 → Amb) ∘
      thetaLine (includeZero (B₀ P₀)) := by
    filter_upwards [hθ] with t ht
    change flow (t,p) = a (thetaLine (includeZero (B₀ P₀)) t)
    rw [hbase,ha,ambient_raw_apply,reindex_central_time]
    exact ht.symm
  have hμeq : μ =ᶠ[𝓝 p] (fun x : Amb ↦ (h.c x).2.1) := by
    filter_upwards [h.c.open_source.mem_nhds h.mem_center] with x hx
    exact (h.moment_here x hx).symm
  have hμD : DifferentiableAt ℝ (fun x : Amb ↦ (h.c x).2.1) p :=
    (h.smooth_here.differentiableAt (by simp)).snd.fst
  have hμ : MDifferentiableAt IA IR μ p := (hμD.congr_of_eventuallyEq hμeq).mdifferentiableAt
  have hηp : projectEta (B₀ P₀) = κ (Qmap P₀) := (hproj.self_of_nhds).symm
  have hcI : MDifferentiableAt I₂ IQ (κ.symm : Eta → ActualQuotient (G := G) μ)
      (projectEta (B₀ P₀)) := by
    rw [hηp]
    exact hc₁.mdifferentiableAt_symm (κ.map_source hc0)
  have hηD : MDifferentiableAt IL I₂
      ((projectEta : V 3 → Eta) ∘ (B₀ : ZeroFiber μ → V 3)) P₀ :=
    projectEta.mdifferentiableAt.comp P₀ (hb₁.mdifferentiableAt hb0)
  have hπD : MDifferentiableAt IL IQ
      (κ.symm ∘ (projectEta : V 3 → Eta) ∘ (B₀ : ZeroFiber μ → V 3)) P₀ :=
    hcI.comp P₀ hηD
  have hπeq : Qmap =ᶠ[𝓝 P₀] (κ.symm ∘ (projectEta : V 3 → Eta) ∘ (B₀ : ZeroFiber μ → V 3)) := by
    filter_upwards [hη] with x hx
    change Qmap x = κ.symm (projectEta (B₀ x))
    rw [zeroChart_transverse μ flow s u p hp h x,hx.2,κ.left_inv hx.1]
  have hπ : MDifferentiableAt IL IQ Qmap P₀ := hπD.congr_of_eventuallyEq hπeq
  let a' : OldAdapted :=
    ⟨a,B₀,κ,(fun t : ℝ ↦ flow (t,p)),ha₁,hb₁,hc₁,hb0,hbase.symm ▸ ha0,hc0,hπ,hμ,
      hincl,hproj,hm,horbit⟩
  exact ⟨a',ha,rfl,rfl,rfl⟩

include γ s₀ hs hκs hAct hb₁ hc₁ in
/-- On these same actual named charts, the earlier native tangent
theorem now proves literal pullback equality at the original point. -/
theorem actual_same_chart_tangent_pullback
    (w : NativeTwo Amb)
    (hham : ∀ v : Amb,
      w ![(mfderiv IR IA (fun t : ℝ ↦ flow (t,p)) 0 : ℝ →L[ℝ] Amb) (1 : ℝ),v] =
        (mfderiv IA IR μ p : Amb →L[ℝ] ℝ) v) :
    ∃ a : OldAdapted, (∀ z, a.a z = A₀ z) ∧ a.b = B₀ ∧ a.c = κ ∧
      a.orbit = (fun t : ℝ ↦ flow (t,p)) ∧
      w.compContinuousLinearMap (mfderiv IL IA (Subtype.val : ZeroFiber μ → Amb) P₀ : L →L[ℝ] Amb) =
        (actualTransverseTangentTensor μ Qmap P₀ a w).compContinuousLinearMap
          (mfderiv IL IQ Qmap P₀ : L →L[ℝ] F) := by
  obtain ⟨a,ha,hb,hc,ho⟩ :=
    exists_assembled_original_adapted_charts (G := G) (L := L) (F := F) μ flow s u p hp h
      γ s₀ κ hs hκs hAct hb₁ hc₁
  refine ⟨a,ha,hb,hc,ho,actual_tangent_pullbacks_equal μ Qmap P₀ a w ?_⟩
  intro v
  have hvel : actualOrbitVelocity μ Qmap P₀ a =
      (mfderiv IR IA (fun t : ℝ ↦ flow (t,p)) 0 : ℝ →L[ℝ] Amb) (1 : ℝ) :=
    congrArg (fun f : ℝ → Amb ↦ (mfderiv IR IA f 0 : ℝ →L[ℝ] Amb) (1 : ℝ)) ho
  change w ![actualOrbitVelocity μ Qmap P₀ a,v] = (mfderiv IA IR μ p : Amb →L[ℝ] ℝ) v
  rw [hvel]
  exact hham v

#print axioms exists_native_regular_ambient_chart
#print axioms exists_assembled_original_adapted_charts
#print axioms actual_same_chart_tangent_pullback
end CannasHarness.Ch23CircleSameChartPullback
