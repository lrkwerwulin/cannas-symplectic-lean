import CannasHarness.Chapter11HoferNativeBubbleFirstJets

/-! A genuinely native cylindrical CR equation is closed under
target tangent-bundle and real first-jet convergence. Projection
onto the actual contact hyperplane is continuous as a continuous
fiber-linear operation, without identifying different fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

private theorem continuous_native_bundle_fiber_sub_smul
    {X : Type*} [TopologicalSpace X] (p : X→M) (hp : Continuous p)
    (v w : X→E) (c : X→ℝ) (hc : Continuous c)
    (hv : Continuous (fun x : X=>(⟨p x,v x⟩ : TB)))
    (hw : Continuous (fun x : X=>(⟨p x,w x⟩ : TB))) :
    Continuous (fun x : X=>(⟨p x,v x-c x • w x⟩ : TB)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let F : X→TB := fun y=>⟨p y,v y-c y • w y⟩
  let e := trivializationAt E (TangentSpace IE) (p x)
  change ContinuousAt F x
  refine (FiberBundle.continuousAt_totalSpace E F).mpr ⟨hp.continuousAt,?_⟩
  have hv' : ContinuousAt (fun y : X=>(e (⟨p y,v y⟩ : TB)).2) x :=
    ((FiberBundle.continuousAt_totalSpace E (fun y : X=>(⟨p y,v y⟩ : TB))).mp hv.continuousAt).2
  have hw' : ContinuousAt (fun y : X=>(e (⟨p y,w y⟩ : TB)).2) x :=
    ((FiberBundle.continuousAt_totalSpace E (fun y : X=>(⟨p y,w y⟩ : TB))).mp hw.continuousAt).2
  have hX : p x∈e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace IE) (p x)
  have hY : ∀ᶠ y : X in 𝓝 x,p y∈e.baseSet :=
    hp.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hX)
  have hEq (y : X) (hy : p y∈e.baseSet) :
      (e (F y)).2=(e (⟨p y,v y⟩ : TB)).2-c y • (e (⟨p y,w y⟩ : TB)).2 := by
    unfold F
    simp only [←e.continuousLinearMapAt_apply_of_mem (R:=ℝ) hy,map_sub,map_smul]
  exact (hv'.sub (hc.continuousAt.smul hw')).congr_of_eventuallyEq (hY.mono hEq)

def nativeBubbleTotalReebProjection (α : Form E M 1) (R : SmoothVectorField E M) (x : TB) : TB :=
  ⟨x.proj,reebProjection α R x.proj x.2⟩

theorem native_bubble_total_reeb_projection_continuous
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) :
    Continuous (nativeBubbleTotalReebProjection α R) := by
  let p : TB→M := fun x=>x.proj
  let v : TB→E := fun x=>x.2
  let w : TB→E := fun x=>R.atPoint (p x)
  have hp : Continuous p := FiberBundle.continuous_proj E (TangentSpace IE)
  have hv : Continuous (fun x : TB=>(⟨p x,v x⟩ : TB)) := continuous_id
  have hw : Continuous (fun x : TB=>(⟨p x,w x⟩ : TB)) := R.smooth.continuous.comp hp
  have h := continuous_native_bundle_fiber_sub_smul p hp v w (nativeHorizontalCovectorValue α)
    (native_horizontal_covector_value_continuous α hα) hv hw
  refine h.congr ?_
  intro x
  change (⟨p x,v x-(nativeHorizontalCovectorValue α x) • w x⟩ : TB)=
    ⟨p x,reebProjection α R (p x) (v x)⟩
  rw [reebProjection_apply]
  rfl

/-- At one fixed base point, any two possible limits of a native
tangent sequence have identical fiber vectors, by the actual local
linear trivialization and real Hausdorff uniqueness. -/
theorem native_bubble_same_base_tangent_limit_unique
    {X : Type*} {l : Filter X} [NeBot l] (f : X→TB) (p : M) (v w : E)
    (hv : Tendsto f l (𝓝 (⟨p,v⟩ : TB))) (hw : Tendsto f l (𝓝 (⟨p,w⟩ : TB))) :
    v=w := by
  let e := trivializationAt E (TangentSpace IE) p
  have hb : p∈e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace IE) p
  have hv0 : (⟨p,v⟩ : TB)∈e.source := e.mem_source.mpr hb
  have hw0 : (⟨p,w⟩ : TB)∈e.source := e.mem_source.mpr hb
  exact (e.continuousLinearEquivAt ℝ p hb).injective
    (tendsto_nhds_unique ((e.tendsto_nhds_iff hv0).mp hv).2 ((e.tendsto_nhds_iff hw0).mp hw).2)

theorem actual_native_bubble_CR_closed
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (hJets : NativeBubbleFirstJets (E:=E) uₙ aₙ u a)
    (hCR : ∀ z : P,∀ᶠ n : ℕ in atTop,CylindricalCRAt α R (J (uₙ n z)) (uₙ n) (aₙ n) z)
    (z : P) : CylindricalCRAt α R (J (u z)) u a z := by
  let D (n : ℕ) (v : P) : E := mfderiv IP IE (uₙ n) z v
  let D₀ (v : P) : E := mfderiv IP IE u z v
  have hαcol (v : P) : Tendsto (fun n=>Form.eval₁ α (uₙ n z) (D n v)) atTop
      (𝓝 (Form.eval₁ α (u z) (D₀ v))) :=
    (native_horizontal_covector_value_continuous α hα).continuousAt.tendsto.comp
      (hJets.tangent_columns z v)
  constructor
  · have hEq : (fun n=>fderiv ℝ (aₙ n) z domainS)=ᶠ[atTop]
        (fun n=>Form.eval₁ α (uₙ n z) (D n domainT)) :=
      (hCR z).mono (fun _ h=>h.real_s)
    exact tendsto_nhds_unique ((hJets.real_columns z domainS).congr' hEq) (hαcol domainT)
  · have hEq : (fun n=>fderiv ℝ (aₙ n) z domainT)=ᶠ[atTop]
        (fun n=> -Form.eval₁ α (uₙ n z) (D n domainS)) :=
      (hCR z).mono (fun _ h=>h.real_t)
    exact tendsto_nhds_unique ((hJets.real_columns z domainT).congr' hEq) (hαcol domainS).neg
  · let H (n : ℕ) (v : P) : E := reebProjection α R (uₙ n z) (D n v)
    let H₀ (v : P) : E := reebProjection α R (u z) (D₀ v)
    have hP (v : P) : Tendsto (fun n=>(⟨uₙ n z,H n v⟩ : TB)) atTop
        (𝓝 (⟨u z,H₀ v⟩ : TB)) :=
      (native_bubble_total_reeb_projection_continuous α hα R).continuousAt.tendsto.comp
        (hJets.tangent_columns z v)
    have hJ : Tendsto (fun n=>(⟨uₙ n z,J (uₙ n z) (H n domainS)⟩ : TB)) atTop
        (𝓝 (⟨u z,J (u z) (H₀ domainS)⟩ : TB)) :=
      hJC.continuousAt.tendsto.comp (hP domainS)
    have hEq : (fun n=>(⟨uₙ n z,H n domainT⟩ : TB))=ᶠ[atTop]
        (fun n=>(⟨uₙ n z,J (uₙ n z) (H n domainS)⟩ : TB)) :=
      (hCR z).mono (fun n h=>congrArg (fun v : E=>(⟨uₙ n z,v⟩ : TB)) h.horizontal_t)
    exact native_bubble_same_base_tangent_limit_unique _ (u z) _ _
      ((hP domainT).congr' hEq) hJ

#print axioms native_bubble_total_reeb_projection_continuous
#print axioms native_bubble_same_base_tangent_limit_unique
#print axioms actual_native_bubble_CR_closed
end CannasHarness.Smooth.Ch11HoferNativeBubble
