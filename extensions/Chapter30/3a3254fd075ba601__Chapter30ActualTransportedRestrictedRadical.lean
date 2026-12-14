import CannasHarness.Chapter30ActualMarkedHamiltonianRadicalAlgebra
import CannasHarness.Chapter30ActualTransportedLevelMarkedOrbit
import CannasHarness.Chapter30ActualTransportedPhysicalTangentKernel

/-! On the actual transported level the actual ambient two-tensor
pulls back without any supplied reduced form. Its radical is
exactly the derivative of the original group orbit on this same
level. This is a tensor statement, not closedness or reduction
on an independently chosen quotient atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι G E F M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualTransportedRadicalProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- The actual tensor obtained by restricting the original ambient
two-tensor along the literal inclusion, without input at the target. -/
def bookActualTransportedRestrictedTwoTensor (Ω : BookNativeTwoForm E M) : BookNativeTwoForm F Lt := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  exact bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : Lt → M) Ω

theorem book_actual_transported_restricted_two_pair (Ω : BookNativeTwoForm E M)
    (y : Lt) (a b : F) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    let A : F →L[ℝ] E := mfderiv IF IE (Subtype.val : Lt → M) y
    bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω y ![a,b] = Ω y.val ![A a,A b] := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let A : F →L[ℝ] E := mfderiv IF IE (Subtype.val : Lt → M) y
  change Ω y.val (A ∘ ![a,b]) = Ω y.val ![A a,A b]
  apply congrArg (Ω y.val)
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

section Marked
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G]
local notation "IV" => 𝓘(ℝ,V)

set_option linter.unusedVariables.analyzeTactics true in
/-- The transported level's restricted two-tensor has radical
precisely the actual original marked infinitesimal orbit at the
chosen physical point. The exact tangent kernel, given smooth
ambient orbit, and the original signed Hamiltonian equation are
all used. No physical target reduced tensor or quotient atlas
condition is supplied. -/
theorem book_actual_transported_restricted_radical
    (m : BookActualClockCoordinates ι ≃L[ℝ] V)
    (Ω : BookNativeTwoForm E M)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (y : Lt) (hOrbit : ContMDiffAt IV IE ∞ (fun g : G => g • y.val) (1:G))
    (hΩ : ∀ v : E, (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k)
    (u : F) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    let X := bookActualTransportedMarkedOrbitJet (F:=F) t P m y
    let β := bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω
    Injective X ∧ ((∀ w : F, β y ![u,w] = 0) ↔ ∃ a : Y, X a = u) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let A : F →L[ℝ] E := mfderiv IF IE (Subtype.val : Lt → M) y
  let D : E →L[ℝ] Y := mfderiv IE IY μ y.val
  let R := bookActualPhysicalClockTangentLift (E:=E) (F:=F) P (e.symm y,t)
  let X := bookActualTransportedMarkedOrbitJet (F:=F) t P m y
  let Z := bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val
  let β := bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω
  have hPair (v w : F) : β y ![v,w] = Ω y.val ![A v,A w] :=
    book_actual_transported_restricted_two_pair t P Ω y v w
  obtain ⟨hA,hRange,hR⟩ := book_actual_transported_level_tangent_kernel t P hμ hF hB y
  have hJ : A.comp X = Z :=
    book_actual_transported_marked_orbit_inclusion_jet t P m hμ.continuous hF hB y hOrbit
  have hXZ (a : Y) : A (X a) = Z a := DFunLike.congr_fun hJ a
  have hz : Injective Z := book_marked_hamiltonian_orbit_injective (Ω y.val) D R Z hR hHam
  have hX : Injective X := fun a b h => hz ((hXZ a).symm.trans ((congrArg A h).trans (hXZ b)))
  have hAker (w : F) : D (A w) = 0 := by
    have hmem : A w ∈ A.range := ⟨w,rfl⟩
    rw [hRange] at hmem
    exact hmem
  have hOrt := book_marked_hamiltonian_kernel_orthogonal (Ω y.val) D R Z hR hΩ hHam (A u)
  change Injective X ∧ ((∀ w : F, β y ![u,w] = 0) ↔ ∃ a : Y, X a = u)
  refine ⟨hX,?_⟩
  constructor
  · intro hRad
    obtain ⟨a,ha⟩ := hOrt.mp (fun w hw => by
      have hmem : w ∈ D.ker := hw
      rw [← hRange] at hmem
      obtain ⟨v,hv⟩ := hmem
      have hva : A v = w := hv
      exact (congrArg (fun z : E => Ω y.val ![A u,z]) hva).symm.trans
        ((hPair u v).symm.trans (hRad v)))
    exact ⟨a,hA ((hXZ a).trans ha)⟩
  · rintro ⟨a,ha⟩ w
    have hu : Z a = A u := (hXZ a).symm.trans (congrArg A ha)
    exact (hPair u w).trans (hOrt.mpr ⟨a,hu⟩ _ (hAker w))

end Marked

/-- Invariance of the restricted tensor follows on the true
transported level from ambient invariance by pullback along the
literal action, whose native smoothness is proved from the real
ambient map. This makes no descent claim. -/
theorem book_actual_transported_restricted_translation_invariant
    (Ω : BookNativeTwoForm E M) (hμ : Continuous μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (g : G) (hg : ContMDiff IE IE ∞ (fun x : M => g • x))
    (hΩg : bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    bookNativeTwoPullback (E:=F) (F:=F) (fun y : Lt => g • y)
      (bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω) = bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let i : Lt → M := Subtype.val
  let A : Lt → Lt := fun y => g • y
  let B : M → M := fun x => g • x
  have hi : ContMDiff IF IE ∞ i := book_actual_transported_level_inclusion_smooth t P hF
  have hA : ContMDiff IF IF ∞ A := by
    intro y
    apply book_actual_transported_level_smooth_factor_at t P hμ hB A y
    change ContMDiffAt IF IE ∞ (B ∘ i) y
    exact (hg (i y)).comp y (hi y)
  change bookNativeTwoPullback (E:=F) (F:=F) A (bookNativeTwoPullback (E:=F) (F:=E) i Ω) =
    bookNativeTwoPullback (E:=F) (F:=E) i Ω
  calc
    _ = bookNativeTwoPullback (E:=F) (F:=E) (i ∘ A) Ω :=
      (book_native_two_pullback_comp A i (hA.mdifferentiable (by simp)) (hi.mdifferentiable (by simp)) Ω).symm
    _ = bookNativeTwoPullback (E:=F) (F:=E) (B ∘ i) Ω := rfl
    _ = bookNativeTwoPullback (E:=F) (F:=E) i (bookNativeTwoPullback (E:=E) (F:=E) B Ω) :=
      book_native_two_pullback_comp i B (hi.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) Ω
    _ = _ := congrArg (bookNativeTwoPullback (E:=F) (F:=E) i) hΩg

end Cannas.ActualBookNearbyFree
