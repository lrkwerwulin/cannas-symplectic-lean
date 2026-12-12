import CannasHarness.Chapter11HoferNativeBishopSameCayleySeamTrace

/-! The true derivative, not only differing map values, stays nonzero
at arbitrarily close points on the original strict left. The exact
inverse native chart prevents both original first jets from vanishing. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)

theorem native_hofer_C1_lower_true_derivative_enters_open_left
    (g : P→W) {V : Set P} (hV : IsOpen V) (hg : ContDiffOn ℝ 1 g V)
    (x : P) (hx : x∈V) (hLeft : x∈nativeHoferCRClosedLeft)
    (m : ℝ) (hm : m<‖fderiv ℝ g x‖) {δ : ℝ} (hδ : 0<δ) :
    ∃ z∈(V∩nativeHoferCROpenLeft)∩ball x δ,m<‖fderiv ℝ g z‖ := by
  have hD := (hg.continuousOn_fderiv_of_isOpen hV (by rfl) x hx).continuousAt (hV.mem_nhds hx)
  have hn : {z : P|m<‖fderiv ℝ g z‖}∈𝓝 x := hD.norm.preimage_mem_nhds (Ioi_mem_nhds hm)
  have hN : ((V∩ball x δ)∩{z : P|m<‖fderiv ℝ g z‖})∈𝓝 x :=
    inter_mem (inter_mem (hV.mem_nhds hx) (ball_mem_nhds x hδ)) hn
  have hx' : x∈closure nativeHoferCROpenLeft := native_hofer_CR_closure_open_left.symm ▸ hLeft
  obtain ⟨z,⟨⟨hz,hzδ⟩,hNorm⟩,hL⟩ := mem_closure_iff_nhds.mp hx' _ hN
  exact ⟨z,⟨⟨hz,hL⟩,hzδ⟩,hNorm⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

omit [IsManifold IE ∞ M] in
theorem native_hofer_C1_nonzero_chart_jet_implies_nonzero_original_jets
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (hInv : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (g : P→W) {U : Set P} (hU : IsOpen U) (hG : MapsTo g U Q.source)
    (z : P) (hz : z∈U)
    (ha : DifferentiableAt ℝ (fun x=>(Q (g x)).1) z)
    (hu : MDifferentiableAt IP IE (fun x=>(Q (g x)).2) z)
    (hNZ : fderiv ℝ g z≠0) :
    ¬(fderiv ℝ (fun x=>(Q (g x)).1) z=0 ∧ mfderiv IP IE (fun x=>(Q (g x)).2) z=0) := by
  let a := fun x=>(Q (g x)).1
  let u := fun x=>(Q (g x)).2
  let p := fun x=>(a x,u x)
  have hP : p z∈Q.target := Q.map_source (hG hz)
  have hD := ((hInv _ hP).contMDiffAt (Q.open_target.mem_nhds hP)).mdifferentiableAt (by simp)
  have hU' : ∀ᶠ w in 𝓝 z,w∈U := hU.mem_nhds hz
  have hEq : (Q.symm : (ℝ×M)→W)∘p =ᶠ[𝓝 z] g :=
    hU'.mono (fun w hw=>Q.left_inv (hG hw))
  intro hzBoth
  change fderiv ℝ a z=0 ∧ mfderiv IP IE u z=0 at hzBoth
  have hD0 : (fderiv ℝ a z).prod (mfderiv IP IE u z)=0 := by
    rw [hzBoth.1,hzBoth.2]
    exact ContinuousLinearMap.ext fun _=>rfl
  have hP0 : HasMFDerivAt IP IC p z 0 := hD0 ▸ (ha.hasFDerivAt.hasMFDerivAt.prodMk hu.hasMFDerivAt)
  have hComp := (hD.hasMFDerivAt.comp z hP0).mfderiv
  rw [ContinuousLinearMap.comp_zero,hEq.mfderiv_eq (I:=IP) (I':=IW),mfderiv_eq_fderiv] at hComp
  exact hNZ hComp

#print axioms native_hofer_C1_lower_true_derivative_enters_open_left
#print axioms native_hofer_C1_nonzero_chart_jet_implies_nonzero_original_jets
end CannasHarness.Smooth.Ch11HoferNativeBoundary
