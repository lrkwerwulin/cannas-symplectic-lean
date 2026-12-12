import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow
import CannasHarness.Chapter30ActualCompactEmbeddedSmoothLift
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Actual inverse of a proved translating flow tube on the
original compact embedded level. A genuine smooth lift of the
reverse-time point is produced, not assumed. Both ends of the
diffeomorphism carry their native open-subset structures. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

def nativeMomentInterval (δ : ℝ) : Opens ℝ :=
  ⟨Ioo (-δ) δ,isOpen_Ioo⟩

def nativeMomentBand {M : Type*} [TopologicalSpace M] (μ : M → ℝ)
    (hμ : Continuous μ) (δ : ℝ) : Opens M :=
  ⟨μ ⁻¹' Ioo (-δ) δ,isOpen_Ioo.preimage hμ⟩

variable {E M F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IZ" => ModelWithCorners.prod IF IR

/-- An actual complete jointly smooth translating flow yields a
native smooth diffeomorphism onto the entire original band, with
literal forward formula and smoothly lifted backward formula. -/
theorem actual_smooth_moment_band_inverse
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (hP : ContMDiff IP IE ∞ P.eval)
    (i : ClosedSubmanifold F Z E M) (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (hLevel : range i.inclusion=μ ⁻¹' {0})
    (δ : ℝ) (hδ : 0<δ)
    (hClock : ∀ (p : M), μ p∈Ioo (-δ) δ →
      ∀ t∈Ioo (-δ) δ, μ (P.eval (p,t))=μ p+t) :
    ∃ e : Diffeomorph IZ IE (Z × nativeMomentInterval δ) (nativeMomentBand μ hμ.continuous δ) ∞,
      (∀ z t, (e (z,t) : M)=P.eval (i.inclusion z,(t:ℝ))) ∧
      (∀ z t, μ (e (z,t) : M)=(t:ℝ)) ∧
      (∀ p, (e.symm p).2.val=μ (p:M)) ∧
      (∀ p, i.inclusion (e.symm p).1=P.eval ((p:M),-μ (p:M))) := by
  let A := nativeMomentInterval δ
  let U := nativeMomentBand μ hμ.continuous δ
  have h0 : (0:ℝ)∈Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have hZ (z : Z) : μ (i.inclusion z)=0 := by
    have h : i.inclusion z∈μ ⁻¹' {0} := by rw [← hLevel]; exact mem_range_self z
    exact Set.mem_singleton_iff.mp h
  have hOrig (z : Z) (t : A) : μ (P.eval (i.inclusion z,(t:ℝ)))=(t:ℝ) := by
    have hz : μ (i.inclusion z)∈Ioo (-δ) δ := by rw [hZ]; exact h0
    exact (hClock _ hz _ t.2).trans (by rw [hZ,zero_add])
  let forward : Z × A → M := fun q => P.eval (i.inclusion q.1,(q.2:ℝ))
  have hForwardS : ContMDiff IZ IE ∞ forward :=
    hP.comp ((i.closedEmbedding.1.1.comp contMDiff_fst).prodMk
      (contMDiff_subtype_val.comp contMDiff_snd))
  have hForwardU (q : Z × A) : forward q∈U := by
    change μ (P.eval (i.inclusion q.1,(q.2:ℝ)))∈Ioo (-δ) δ
    rw [hOrig]
    exact q.2.2
  let f : Z × A → U := fun q => ⟨forward q,hForwardU q⟩
  have hf : ContMDiff IZ IE ∞ f := (ContMDiff.subtypeVal_comp_iff U f).mp hForwardS
  let reverse : U → M := fun p => P.eval ((p:M),-μ (p:M))
  have hv : ContMDiff IE IE ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hNeg : ContMDiff IR IR ∞ (fun t : ℝ => -t) := contDiff_neg.contMDiff
  have hReverseS : ContMDiff IE IE ∞ reverse :=
    hP.comp (hv.prodMk (hNeg.comp (hμ.comp hv)))
  have hReverseZero (p : U) : μ (reverse p)=0 := by
    have hp : μ (p:M)∈Ioo (-δ) δ := p.2
    have hn : -μ (p:M)∈Ioo (-δ) δ :=
      ⟨by linarith [hp.2],by linarith [hp.1]⟩
    exact (hClock _ hp _ hn).trans (add_neg_cancel _)
  obtain ⟨g₀,hg₀,hg₀I⟩ :=
    actual_compact_embedded_native_smooth_lift_exists i reverse hReverseS (by
      rintro _ ⟨p,rfl⟩
      rw [hLevel]
      exact Set.mem_singleton_iff.mpr (hReverseZero p))
  have hg₀I' (p : U) : i.inclusion (g₀ p)=reverse p := congrFun hg₀I p
  let g₁ : U → A := fun p => ⟨μ (p:M),p.2⟩
  have hg₁ : ContMDiff IE IR ∞ g₁ := (ContMDiff.subtypeVal_comp_iff A g₁).mp (hμ.comp hv)
  let g : U → Z × A := fun p => (g₀ p,g₁ p)
  have hg : ContMDiff IE IZ ∞ g := hg₀.prodMk hg₁
  have hgf (q : Z×A) : g (f q)=q := by
    apply Prod.ext
    · change g₀ (f q)=q.1
      apply i.closedEmbedding.2.1
      rw [hg₀I']
      change P.eval (P.eval (i.inclusion q.1,(q.2:ℝ)),-μ (P.eval (i.inclusion q.1,(q.2:ℝ))))=
        i.inclusion q.1
      rw [hOrig,← P.time_add,neg_add_cancel,P.zero]
    · apply Subtype.ext
      exact hOrig q.1 q.2
  have hfg (p : U) : f (g p)=p := by
    apply Subtype.ext
    change P.eval (i.inclusion (g₀ p),μ (p:M))=(p:M)
    rw [hg₀I']
    change P.eval (P.eval ((p:M),-μ (p:M)),μ (p:M))=(p:M)
    rw [← P.time_add,add_neg_cancel,P.zero]
  let e : Diffeomorph IZ IE (Z×A) U ∞ :=
    {toEquiv := ⟨f,g,hgf,hfg⟩
     contMDiff_toFun := hf
     contMDiff_invFun := hg}
  exact ⟨e,fun _ _ => rfl,hOrig,fun _ => rfl,hg₀I'⟩

#print axioms actual_smooth_moment_band_inverse
end CannasHarness.Smooth.Ch30ActualCircleCoupling
