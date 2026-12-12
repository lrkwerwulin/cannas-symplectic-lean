import CannasHarness.Chapter30ActualLocalNormalizedMomentField
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Compactly many genuine local fields with smooth chart bumps:
construct one native smoothly normalized transverse field on a true
open neighborhood of the compact original regular set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000

noncomputable section
open Set Function Filter Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual native normalized transverse section on an open neighborhood
of any compact regular set, using actual finite compact subcover and
smooth chart bumps. No supplied partition or nonvanishing gradient. -/
theorem actual_native_compact_regular_set_moment_field
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (K : Set M) (hK : IsCompact K)
    (hReg : ∀ p∈K, Surjective (show E →L[ℝ] ℝ from mfderiv IE IR μ p)) :
    ∃ (W : Set M) (V : (q : M) → TangentSpace IE q),
      IsOpen W ∧ K⊆W ∧
      ContMDiffOn IE (IE).tangent ∞ (fun q => (⟨q,V q⟩ : TangentBundle IE M)) W ∧
      ∀ q∈W, (show E →L[ℝ] ℝ from mfderiv IE IR μ q) (V q)=1 := by
  classical
  choose U V hU hCenter hV hDer using
    (fun p : K => actual_native_local_normalized_moment_field μ hμ (p : M) (hReg p p.property))
  have hB (p : K) : ∃ b : SmoothBumpFunction IE (p:M), tsupport b ⊆ U p := by
    obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=IE) (p:M)).mem_iff.mp
      ((hU p).mem_nhds (hCenter p))
    exact ⟨b,hb⟩
  choose b hb using hB
  have hCover : K ⊆ ⋃ p : K, support (b p) := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,(b ⟨p,hp⟩).c_mem_support⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun p : K => support (b p))
    (fun p => (b p).isOpen_support) hCover
  let S : M → ℝ := fun p => ∑ j ∈ s, (b j) p
  have hS : ContMDiff IE IR ∞ S :=
    contMDiff_finsetSum (t:=s) (f:=fun j => (b j : M → ℝ)) (fun j _ => (b j).contMDiff)
  let Y (j : K) : (p : M) → TangentSpace IE p := fun p => (b j) p • V j p
  have hY (j : K) : ContMDiff IE (IE).tangent ∞ (fun p => (⟨p,Y j p⟩ : TangentBundle IE M)) := by
    have hbOn : ContMDiffOn IE IR ∞ (b j) (U j) := (b j).contMDiff.contMDiffOn
    exact hbOn.smul_section_of_tsupport (hU j) (hb j) (hV j)
  let Ysum : (p : M) → TangentSpace IE p := fun p => ∑ j ∈ s, Y j p
  have hSum : ContMDiff IE (IE).tangent ∞ (fun p => (⟨p,Ysum p⟩ : TangentBundle IE M)) :=
    ContMDiff.sum_section (fun j _ => hY j)
  have hSDer (p : M) : (show E →L[ℝ] ℝ from mfderiv IE IR μ p) (Ysum p)=S p := by
    let D : E →L[ℝ] ℝ := mfderiv IE IR μ p
    have hEach (j : K) : D (Y j p)=(b j) p := by
      let Vp : E := V j p
      change D ((b j) p • Vp)=(b j) p
      by_cases hj : (b j) p=0
      · rw [hj,zero_smul,map_zero]
      · have hjSupp : p∈support (b j) := hj
        have hjU : p∈U j := hb j (subset_closure hjSupp)
        have hJ : D Vp=1 := hDer j p hjU
        rw [map_smul,hJ,smul_eq_mul,mul_one]
    change D (∑ j ∈ s, (show E from Y j p))=∑ j ∈ s, (b j) p
    simp only [map_sum,hEach]
  let W := S ⁻¹' ({0} : Set ℝ)ᶜ
  have hW : IsOpen W := isClosed_singleton.isOpen_compl.preimage hS.continuous
  have hKW : K⊆W := by
    intro p hp
    obtain ⟨j,hjs,hjp⟩ := mem_iUnion₂.mp (hs hp)
    have hBpos : 0<(b j) p := lt_of_le_of_ne (b j).nonneg (Ne.symm hjp)
    have hle : (b j) p≤S p := Finset.single_le_sum (fun i _ => (b i).nonneg) hjs
    exact ne_of_gt (hBpos.trans_le hle)
  have hInvR : ContDiffOn ℝ ∞ (fun r : ℝ => r⁻¹) ({0} : Set ℝ)ᶜ := contDiffOn_inv ℝ
  have hInv : ContMDiffOn IE IR ∞ (fun p => (S p)⁻¹) W :=
    hInvR.contMDiffOn.comp hS.contMDiffOn (fun _ h => h)
  let N : (p : M) → TangentSpace IE p := fun p => (S p)⁻¹ • Ysum p
  have hN : ContMDiffOn IE (IE).tangent ∞ (fun p => (⟨p,N p⟩ : TangentBundle IE M)) W :=
    hInv.smul_section hSum.contMDiffOn
  refine ⟨W,N,hW,hKW,hN,?_⟩
  intro p hp
  have h0 : S p≠0 := hp
  let D : E →L[ℝ] ℝ := mfderiv IE IR μ p
  let Yp : E := Ysum p
  have hDy : D Yp=S p := hSDer p
  change D ((S p)⁻¹ • Yp)=1
  rw [map_smul,hDy,smul_eq_mul]
  exact inv_mul_cancel₀ h0

#print axioms actual_native_compact_regular_set_moment_field
end CannasHarness.Smooth.Ch30ActualCircleCoupling
