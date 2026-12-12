import CannasHarness.Chapter30ActualMomentTubeDifferential
import CannasHarness.Chapter30NativeOriginalCircleZeroSlice

/-! Exact ambient zero-slice pencil for the actual smooth moment
tube. The model term is the original signed coupling value
i*ω + α∧dx. Every real pencil parameter is nondegenerate on the
zero slice (not yet a uniform neighborhood or Moser result). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

section Algebra
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E]

/-- A moment-preserving linear full first jet and the prescribed
normalized coupling both induce the same leaf bilinear form and
normalized cross covectors. The affine combination is therefore
truly nondegenerate at zero for every real pencil parameter. -/
theorem actual_moment_preserving_zero_jet_pencil_nondegenerate
    (Ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hΩ : ∀ u : E, (∀ v : E,Ω ![u,v]=0) → u=0)
    (A : F→L[ℝ] E) (B : E→L[ℝ] ℝ) (T : (F×ℝ)→L[ℝ] E)
    (hA : Injective A) (hK : LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap)
    (J : F) (hHam : ∀ x : E,B x=Ω ![A J,x])
    (hT₀ : ∀ u : F,T (u,0)=A u) (hTμ : ∀ q : F×ℝ,B (T q)=q.2)
    (α : F→L[ℝ] ℝ) (hα : α J=1) (τ : ℝ) (q : F×ℝ)
    (hZero : ∀ v : F×ℝ, (1-τ)*Ω ![T q,T v]+
      τ*(Ω ![A q.1,A v.1]+α q.1*v.2-q.2*α v.1)=0) : q=0 := by
  let C := nativePairContraction Ω
  let Y := T (0,1)
  let β : F →L[ℝ] ℝ := -((C Y).comp A)
  have hβ (u : F) : β u=C (A u) Y := by
    change -C Y (A u)=C (A u) Y
    rw [show C Y (A u)=-C (A u) Y from nativePairContraction_swap Ω Y (A u),neg_neg]
  have hBY : B Y=1 := hTμ (0,1)
  have hβJ : β J=1 := (hβ J).trans ((nativePairContraction_eval Ω (A J) Y).trans
    ((hHam Y).symm.trans hBY))
  have hTY (u : F) (s : ℝ) : T (u,s)=A u+s • Y := by
    have h : (u,s)=(u,(0:ℝ))+s • ((0:F),(1:ℝ)) := by ext <;> simp
    calc
      T (u,s)=T ((u,(0:ℝ))+s • ((0:F),(1:ℝ))) := congrArg T h
      _=A u+s • Y := by rw [map_add,map_smul,hT₀]
  have hPair (u v : F) (s t : ℝ) :
      Ω ![T (u,s),T (v,t)]=Ω ![A u,A v]+β u*t-s*β v := by
    have hYY : C Y Y=0 := nativePairContraction_self Ω Y
    have hY (x : F) : C Y (A x)= -β x :=
      (nativePairContraction_swap Ω Y (A x)).trans (congrArg Neg.neg (hβ x).symm)
    rw [hTY,hTY]
    rw [← nativePairContraction_eval Ω, ← nativePairContraction_eval Ω]
    change C (A u+s • Y) (A v+t • Y)=C (A u) (A v)+β u*t-s*β v
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul,hYY,hY,← hβ,mul_zero,add_zero]
    ring
  let γ : F→L[ℝ] ℝ := (1-τ) • β+τ • α
  have hγ : γ J=1 := by simp [γ,hβJ,hα]
  obtain ⟨_W,L,_hW,_hWα,_hWF,_hWμ,hL⟩ :=
    native_signed_transverse_split Ω hΩ A B hA hK γ J hγ hHam
  apply L.injective
  rw [map_zero]
  apply hΩ
  intro b
  obtain ⟨v,rfl⟩ := L.surjective b
  have hL' : Ω ![L q,L v]=Ω ![A q.1,A v.1]+γ q.1*v.2-q.2*γ v.1 :=
    hL q.1 v.1 q.2 v.2
  have hP : Ω ![T q,T v]=Ω ![A q.1,A v.1]+β q.1*v.2-q.2*β v.1 :=
    hPair q.1 v.1 q.2 v.2
  calc
    Ω ![L q,L v]=Ω ![A q.1,A v.1]+γ q.1*v.2-q.2*γ v.1 := hL'
    _=(1-τ)*Ω ![T q,T v]+τ*(Ω ![A q.1,A v.1]+α q.1*v.2-q.2*α v.1) := by
      rw [hP]
      simp only [γ,add_apply,smul_apply,smul_eq_mul]
      ring
    _=0 := hZero v
end Algebra

section Actual
variable {E F M Z G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR

omit [CompleteSpace E] [CompleteSpace F] [IsManifold 𝓘(ℝ,F) ∞ Z] [T2Space M] [CompactSpace Z] in
/-- The actual tube pulls the original native Hamiltonian equation
back to the same moment coordinate on the entire interval. -/
theorem actual_smooth_tube_pulled_hamiltonian
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (δ : ℝ) (f : Z×nativeMomentInterval δ→M) (hf : ContMDiff IZ IE ∞ f)
    (hEq : ∀ g z t,f (φ.action g z,t)=ψ.action g (f (z,t)))
    (hM : ∀ z t,μ (f (z,t))=(t:ℝ))
    (hHam : ∀ (p : M) (v : E),
      (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (q : Z×nativeMomentInterval δ) (v : F×ℝ) :
    let T : (F×ℝ)→L[ℝ] E := mfderiv IZ IE f q
    Form.eval₂ w.form (f q) (T (φ.fundamental (1:ℝ) q.1,0)) (T v)=v.2 := by
  let T : (F×ℝ)→L[ℝ] E := mfderiv IZ IE f q
  have hT : T (φ.fundamental (1:ℝ) q.1,0)=ψ.fundamental (1:ℝ) (f q) :=
    actual_smooth_moment_tube_mderiv_fundamental δ f hf ψ φ hEq q.1 q.2 1
  change Form.eval₂ w.form (f q) (T (φ.fundamental (1:ℝ) q.1,0)) (T v)=v.2
  rw [hT]
  exact (hHam (f q) (T v)).symm.trans (actual_smooth_moment_tube_mderiv_second δ f hf μ hμ hM q v)

variable [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]

/-- On the literal original zero slice the actual pulled form and
the original normalized coupling value yield a nondegenerate
affine pencil. This conclusion uses the actual native moment and
zero-slice first jets, and the genuine regular level tangent kernel. -/
theorem actual_smooth_circle_moment_tube_zero_pencil
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (δ : ℝ) (t₀ : nativeMomentInterval δ) (f : Z×nativeMomentInterval δ→M)
    (hf : ContMDiff IZ IE ∞ f) (hZeroSlice : ∀ z, f (z,t₀)=i.inclusion z)
    (hMoment : ∀ z t, μ (f (z,t))=(t:ℝ))
    (α : Form F Z 1) (hα : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (z : Z) (τ : ℝ) (q : F×ℝ) :
    let T : (F×ℝ)→L[ℝ] E := mfderiv IZ IE f (z,t₀)
    let β : Form F Z 2 := Form.pullback i.inclusion w.form
    (∀ v : F×ℝ, (1-τ)*Form.eval₂ w.form (i.inclusion z) (T q) (T v)+
      τ*(Form.eval₂ β z q.1 v.1+Form.eval₁ α z q.1*v.2-q.2*Form.eval₁ α z v.1)=0) → q=0 := by
  dsimp only
  let T : (F×ℝ)→L[ℝ] E := mfderiv IZ IE f (z,t₀)
  let A : F→L[ℝ] E := mfderiv IF IE i.inclusion z
  let B : E→L[ℝ] ℝ := mfderiv IE IR μ (i.inclusion z)
  let Ω : E [⋀^Fin 2]→L[ℝ] ℝ := w.form (i.inclusion z)
  let J := φ.fundamental (1:ℝ) z
  let a : F→L[ℝ] ℝ := nativeOneCovector (α z)
  have hK : LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap :=
    (actual_free_circle_level_native_tangent_geometry ψ φ w μ hμ i 0 hLevel hI hFree hHam z).2.1
  have hT₀ (u : F) : T (u,0)=A u := actual_smooth_moment_tube_mderiv_zero_tangent δ t₀ f hf i hZeroSlice z u
  have hTμ (v : F×ℝ) : B (T v)=v.2 := by
    let C : E→L[ℝ] ℝ := mfderiv IE IR μ (f (z,t₀))
    have hC : C=B := congrArg (fun p : M => (show E→L[ℝ] ℝ from mfderiv IE IR μ p)) (hZeroSlice z)
    exact (congrArg (fun L : E→L[ℝ] ℝ => L (T v)) hC.symm).trans
      (actual_smooth_moment_tube_mderiv_second δ f hf μ hμ hMoment (z,t₀) v)
  have hAJ : A J=ψ.fundamental (1:ℝ) (i.inclusion z) :=
    actual_circle_level_fundamental_pushforward ψ φ i hI z 1
  have hB (v : E) : B v=Ω ![A J,v] := by
    rw [hAJ]
    exact hHam (i.inclusion z) v
  have ha (u : F) : a u=Form.eval₁ α z u := nativeOneCovector_eval (E:=F) (α z) u
  have hND : ∀ p : E, (∀ v : E,Ω ![p,v]=0) → p=0 := w.isSymplectic.2.2 (i.inclusion z)
  intro hZero
  refine actual_moment_preserving_zero_jet_pencil_nondegenerate Ω hND A B T
    (i.closedEmbedding.1.2 z) hK J hB hT₀ hTμ a ((ha J).trans (hα z)) τ q ?_
  intro v
  have hh : Form.eval₂ (Form.pullback i.inclusion w.form : Form F Z 2) z q.1 v.1=
      Ω ![A q.1,A v.1] := by
    change Ω (fun j => A (![q.1,v.1] j))=Ω ![A q.1,A v.1]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [ha,ha,← hh]
  exact hZero v
end Actual

#print axioms actual_moment_preserving_zero_jet_pencil_nondegenerate
#print axioms actual_smooth_tube_pulled_hamiltonian
#print axioms actual_smooth_circle_moment_tube_zero_pencil
end CannasHarness.Smooth.Ch30ActualCircleCoupling
