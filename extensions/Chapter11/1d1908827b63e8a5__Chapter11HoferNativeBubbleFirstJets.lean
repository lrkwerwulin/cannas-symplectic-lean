import CannasHarness.Chapter11HoferNativeBundleEvaluations
import CannasHarness.Chapter11HoferNativeSupremumEnergy

/-! Whole-plane blow-up jets are compared in the actual native
tangent bundle. Joint two-form evaluations live on pairs of
tangent vectors over the same target point. No global frame. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch16LocalExteriorCalculus
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

abbrev NativeBubbleTangentPair (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  {w : TangentBundle 𝓘(ℝ,E) M × TangentBundle 𝓘(ℝ,E) M // w.1.proj=w.2.proj}

local notation "TP" => NativeBubbleTangentPair E M

def nativeBubblePair (p : M) (v w : E) : TP :=
  ⟨(⟨p,v⟩,⟨p,w⟩),rfl⟩

def nativeBubblePairEvaluation (β : Form E M 2) (w : TP) : ℝ :=
  Form.eval₂ β w.val.1.proj w.val.1.2 w.val.2.2

theorem native_bubble_pair_evaluation_continuous (β : Form E M 2) (hβ : β.IsSmooth) :
    Continuous (nativeBubblePairEvaluation β) := by
  let p (w : TP) : M := w.val.1.proj
  let v (w : TP) : Fin 2→E := ![w.val.1.2,w.val.2.2]
  have hp : Continuous p :=
    (FiberBundle.continuous_proj E (TangentSpace IE)).comp
      (continuous_fst.comp continuous_subtype_val)
  have hv (i : Fin 2) : Continuous (fun w : TP=>(⟨p w,v w i⟩ : TB)) := by
    fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · have hEq : (fun w : TP=>(⟨p w,v w 1⟩ : TB))=fun w : TP=>w.val.2 := by
        funext z
        rcases z with ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,h⟩
        change x=y at h
        subst y
        rfl
      change Continuous (fun w : TP=>(⟨p w,v w 1⟩ : TB))
      rw [hEq]
      exact continuous_snd.comp continuous_subtype_val
  exact native_form_bundle_family_evaluation_continuous β hβ p hp v hv

theorem native_bubble_two_form_tangent_limit
    (β : Form E M 2) (hβ : β.IsSmooth) {X : Type*} {l : Filter X}
    (p : X→M) (v w : X→E) (p₀ : M) (v₀ w₀ : E)
    (hv : Tendsto (fun x : X=>(⟨p x,v x⟩ : TB)) l (𝓝 (⟨p₀,v₀⟩ : TB)))
    (hw : Tendsto (fun x : X=>(⟨p x,w x⟩ : TB)) l (𝓝 (⟨p₀,w₀⟩ : TB))) :
    Tendsto (fun x : X=>Form.eval₂ β (p x) (v x) (w x)) l (𝓝 (Form.eval₂ β p₀ v₀ w₀)) := by
  have hP : Tendsto (fun x : X=>nativeBubblePair (p x) (v x) (w x)) l
      (𝓝 (nativeBubblePair p₀ v₀ w₀)) := by
    apply tendsto_subtype_rng.mpr
    exact hv.prodMk_nhds hw
  exact (native_bubble_pair_evaluation_continuous β hβ).continuousAt.tendsto.comp hP

/-- Native direction of a plane map, as an actual point of the true
tangent bundle, not a pair in a chosen global trivialization. -/
def nativeBubbleDirection (u : P→M) (z v : P) : TB :=
  ⟨u z,mfderiv IP IE u z v⟩

/-- Pointwise first-jet convergence. This is weaker than local
uniform C¹ convergence and is not asserted to be automatic. -/
structure NativeBubbleFirstJets (uₙ : ℕ→P→M) (aₙ : ℕ→P→ℝ) (u : P→M) (a : P→ℝ) : Prop where
  height : ∀ z, Tendsto (fun n=>aₙ n z) atTop (𝓝 (a z))
  real_columns : ∀ z v, Tendsto (fun n=>fderiv ℝ (aₙ n) z v) atTop (𝓝 (fderiv ℝ a z v))
  tangent_columns : ∀ z v,
    Tendsto (fun n=>nativeBubbleDirection (E:=E) (uₙ n) z v) atTop (𝓝 (nativeBubbleDirection (E:=E) u z v))

def nativeBubbleCutoffJet (α : Form E M 1) (u : P→M) (a : P→ℝ)
    (c : AdmissibleHoferCutoff) (z : P) : ℝ :=
  deriv c.toFun (a z)*
    (fderiv ℝ a z domainS*Form.eval₁ α (u z) (mfderiv IP IE u z domainT) -
     fderiv ℝ a z domainT*Form.eval₁ α (u z) (mfderiv IP IE u z domainS)) +
  c.toFun (a z)*Form.eval₂ (Form.exteriorDerivative α) (u z)
    (mfderiv IP IE u z domainS) (mfderiv IP IE u z domainT)

theorem native_bubble_cutoff_jet_is_actual
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (ha : ContDiffOn ℝ ∞ a U) (c : AdmissibleHoferCutoff) (z : P) (hz : z∈U) :
    actualHoferDensity α u a c.toFun z=nativeBubbleCutoffJet α u a c z :=
  actual_cutoff_pullback_exterior_pair α hα u hU hu a c.toFun z hz
    (((ha z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    (c.smooth.differentiable (by simp) (a z)) domainS domainT

theorem native_bubble_cutoff_jet_tendsto
    (α : Form E M 1) (hα : α.IsSmooth) {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (hJ : NativeBubbleFirstJets (E:=E) uₙ aₙ u a) (c : AdmissibleHoferCutoff) (z : P) :
    Tendsto (fun n=>nativeBubbleCutoffJet α (uₙ n) (aₙ n) c z) atTop
      (𝓝 (nativeBubbleCutoffJet α u a c z)) := by
  have hαv (v : P) : Tendsto (fun n=>Form.eval₁ α (uₙ n z) (mfderiv IP IE (uₙ n) z v))
      atTop (𝓝 (Form.eval₁ α (u z) (mfderiv IP IE u z v))) :=
    (native_horizontal_covector_value_continuous α hα).continuousAt.tendsto.comp
      (hJ.tangent_columns z v)
  have hD := native_bubble_two_form_tangent_limit _ (exteriorDerivative_isSmooth α hα)
    (fun n=>uₙ n z) (fun n=>mfderiv IP IE (uₙ n) z domainS)
    (fun n=>mfderiv IP IE (uₙ n) z domainT) (u z)
    (mfderiv IP IE u z domainS) (mfderiv IP IE u z domainT)
    (hJ.tangent_columns z domainS) (hJ.tangent_columns z domainT)
  have hφ := c.smooth.continuous.continuousAt.tendsto.comp (hJ.height z)
  have hφd := (c.smooth.continuous_deriv (by simp)).continuousAt.tendsto.comp (hJ.height z)
  exact (hφd.mul (((hJ.real_columns z domainS).mul (hαv domainT)).sub
    ((hJ.real_columns z domainT).mul (hαv domainS)))).add (hφ.mul hD)

/-- A real positive normalized native first derivative precludes a
constant limit. The continuous fiber speed is supplied explicitly;
it is required to vanish on the actual zero section. -/
theorem native_bubble_normalized_jet_nonconstant
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (hJ : NativeBubbleFirstJets (E:=E) uₙ aₙ u a) (z v : P)
    (speed : TB→ℝ) (hs : Continuous speed)
    (hzero : ∀ p : M,speed (⟨p,0⟩ : TB)=0)
    (hNorm : Tendsto (fun n=>‖fderiv ℝ (aₙ n) z v‖ + speed (nativeBubbleDirection (uₙ n) z v))
      atTop (𝓝 1)) :
    ∃ x y : P,(a x,u x)≠(a y,u y) := by
  have hLim : Tendsto (fun n=>‖fderiv ℝ (aₙ n) z v‖ + speed (nativeBubbleDirection (uₙ n) z v))
      atTop (𝓝 (‖fderiv ℝ a z v‖ + speed (nativeBubbleDirection u z v))) :=
    (hJ.real_columns z v).norm.add (hs.continuousAt.tendsto.comp (hJ.tangent_columns z v))
  have hEq := tendsto_nhds_unique hLim hNorm
  by_contra! h
  have ha : a=Function.const P (a z) := funext (fun v=>congrArg Prod.fst (h v z))
  have hu : u=Function.const P (u z) := funext (fun v=>congrArg Prod.snd (h v z))
  rw [ha,hu] at hEq
  have hc : (show P→L[ℝ]E from mfderiv IP IE (Function.const P (u z)) z)=0 :=
    (hasMFDerivAt_const (I:=IP) (I':=IE) (u z) z).mfderiv
  have hcv : mfderiv IP IE (Function.const P (u z)) z v = (0:E) :=
    congrArg (fun L : P→L[ℝ]E=>L v) hc
  have hc1 : nativeBubbleDirection (E:=E) (Function.const P (u z)) z v=(⟨u z,0⟩ : TB) :=
    congrArg (fun t : E=>(⟨u z,t⟩ : TB)) hcv
  exact zero_ne_one (by
    simpa only [fderiv_const,Pi.zero_apply,zero_apply,norm_zero,zero_add,hc1,hzero] using hEq)

#print axioms native_bubble_pair_evaluation_continuous
#print axioms native_bubble_two_form_tangent_limit
#print axioms native_bubble_cutoff_jet_tendsto
#print axioms native_bubble_normalized_jet_nonconstant
end CannasHarness.Smooth.Ch11HoferNativeBubble
