import CannasHarness.Chapter11HoferNativeBishopCoordinateFirstJetsFromObservation

/-! Actual coordinate first jets recover both the real height
derivative and the physical tangent-bundle point through the
genuine smooth inverse chart. No global tangent trivialization
or assumed convergence in an abstract jet carrier is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,P)
local notation "TF" => TangentBundle IF F
local notation "TM" => TangentBundle IE M

theorem native_bishop_actual_chart_inverse_true_first_jets
    {T : Set F} (hT : IsOpen T) (u₀ : F→M) (a₀ : F→ℝ)
    (hu₀ : ContMDiffOn IF IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (f : ℕ→P→F) (f₀ : P→F) (u : ℕ→P→M) (a : ℕ→P→ℝ)
    (v : P→M) (b : P→ℝ) (z e : P)
    (h0 : f₀ z∈T) (hd₀ : DifferentiableAt ℝ f₀ z)
    (hU₀ : v =ᶠ[𝓝 z] u₀∘f₀) (hA₀ : b =ᶠ[𝓝 z] a₀∘f₀)
    (hLate : ∀ᶠ n in atTop,f n z∈T ∧ DifferentiableAt ℝ (f n) z ∧
      u n =ᶠ[𝓝 z] u₀∘f n ∧ a n =ᶠ[𝓝 z] a₀∘f n)
    (hF : Tendsto (fun n=>f n z) atTop (𝓝 (f₀ z)))
    (hFD : Tendsto (fun n=>fderiv ℝ (f n) z) atTop (𝓝 (fderiv ℝ f₀ z))) :
    Tendsto (fun n=>fderiv ℝ (a n) z e) atTop (𝓝 (fderiv ℝ b z e)) ∧
      Tendsto (fun n=>nativeBubbleDirection (E:=E) (u n) z e) atTop
        (𝓝 (nativeBubbleDirection (E:=E) v z e)) := by
  have hProj : Continuous (fun D : P→L[ℝ]F=>D e) := (ContinuousLinearMap.apply ℝ F e).continuous
  have hD : Tendsto (fun n=>fderiv ℝ (f n) z e) atTop (𝓝 (fderiv ℝ f₀ z e)) :=
    hProj.continuousAt.tendsto.comp hFD
  have hOne : (1:ℕ∞ω)≤∞ := by simp
  have hAD := (ha₀.of_le hOne).continuousOn_fderiv_of_isOpen hT (by rfl)
  have hAconv : Tendsto (fun n=>fderiv ℝ a₀ (f n z)) atTop (𝓝 (fderiv ℝ a₀ (f₀ z))) :=
    ((hAD _ h0).continuousAt (hT.mem_nhds h0)).tendsto.comp hF
  have hApp : Continuous (fun p : (F→L[ℝ]ℝ)×F=>p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hReal₀ : fderiv ℝ b z=((fderiv ℝ a₀ (f₀ z)).comp (fderiv ℝ f₀ z)) :=
    ((((ha₀ _ h0).contDiffAt (hT.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt.comp z
      hd₀.hasFDerivAt |>.congr_of_eventuallyEq hA₀).fderiv
  constructor
  · rw [hReal₀]
    apply (hApp.continuousAt.tendsto.comp (hAconv.prodMk_nhds hD)).congr'
    filter_upwards [hLate] with n hn
    have hAn := ((ha₀ _ hn.1).contDiffAt (hT.mem_nhds hn.1)).differentiableAt (by simp)
    have hR := ((hAn.hasFDerivAt.comp z hn.2.1.hasFDerivAt).congr_of_eventuallyEq hn.2.2.2).fderiv
    exact (congrArg (fun D : P→L[ℝ]ℝ=>D e) hR).symm
  · let d := fun n=>(⟨f n z,fderiv ℝ (f n) z e⟩:TF)
    let d₀ : TF := ⟨f₀ z,fderiv ℝ f₀ z e⟩
    have hDpair : Tendsto d atTop (𝓝 d₀) :=
      (tangentBundleModelSpaceHomeomorph IF).symm.continuous.continuousAt.tendsto.comp (hF.prodMk_nhds hD)
    let pbase : TF→F := Bundle.TotalSpace.proj
    let L := tangentMap IF IE u₀
    have hLw := hu₀.continuousOn_tangentMapWithin hOne hT.uniqueMDiffOn
    have hL : ContinuousOn L (pbase ⁻¹' T) := by
      apply hLw.congr
      intro p hp
      change p.proj∈T at hp
      change (⟨u₀ p.proj,mfderiv IF IE u₀ p.proj p.2⟩ : TM)=
        ⟨u₀ p.proj,mfderivWithin IF IE u₀ T p.proj p.2⟩
      rw [mfderivWithin_of_isOpen hT hp]
    have hπ : Continuous pbase := FiberBundle.continuous_proj F (TangentSpace IF)
    have hLet : ContinuousAt L d₀ := (hL d₀ h0).continuousAt ((hT.preimage hπ).mem_nhds h0)
    have hTan (g : P→F) (w : P→M) (hg : g z∈T) (hd : DifferentiableAt ℝ g z)
        (he : w =ᶠ[𝓝 z] u₀∘g) :
        L (⟨g z,fderiv ℝ g z e⟩ : TF)=nativeBubbleDirection (E:=E) w z e := by
      have hM := ((hu₀ _ hg).contMDiffAt (hT.mem_nhds hg)).mdifferentiableAt (by simp)
      have hChain := ((hM.hasMFDerivAt.comp z hd.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq he).mfderiv
      have hv := he.eq_of_nhds
      change w z=u₀ (g z) at hv
      change (⟨u₀ (g z),mfderiv IF IE u₀ (g z) (fderiv ℝ g z e)⟩ : TM)=
        ⟨w z,mfderiv IP IE w z e⟩
      have hCols := congrArg (fun D : P→L[ℝ]E=>D e) hChain
      exact Bundle.TotalSpace.ext hv.symm (heq_of_eq hCols.symm)
    rw [←hTan f₀ v h0 hd₀ hU₀]
    apply (hLet.tendsto.comp hDpair).congr'
    filter_upwards [hLate] with n hn
    exact hTan (f n) (u n) hn.1 hn.2.1 hn.2.2.1

#print axioms native_bishop_actual_chart_inverse_true_first_jets
end CannasHarness.Smooth.Ch11HoferNativeBubble
