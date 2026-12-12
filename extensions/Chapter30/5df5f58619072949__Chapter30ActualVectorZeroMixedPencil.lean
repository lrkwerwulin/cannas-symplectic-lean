import CannasHarness.Chapter30ActualVectorBandConnection

/-! Linear zero-slice proof ingredient. The only allowed difference
is the genuine purely normal alternating block; it need not vanish.
No off-zero nondegeneracy or original full band comparison is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Function
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {I F : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Y" => I→ℝ
local notation "Alt2" => ((F×Y) [⋀^Fin 2]→L[ℝ]ℝ)

/-- The identical actual Hamiltonian-normalized level and mixed
blocks suffice for nondegeneracy of the entire affine line of
zero-slice forms. A candidate radical vector tests against all
true infinitesimal orbit axes, so it has zero normal coordinate;
the unchanged mixed/level blocks then reduce to the original form. -/
theorem actual_vector_zero_mixed_pencil_left_nondegenerate
    (S Q : Alt2) (X : I→F)
    (hS : ∀ u : F×Y, (∀ v : F×Y, S ![u,v]=0) → u=0)
    (hHam : ∀ i (v : F×Y), S ![(X i,0),v]=v.2 i)
    (hSame : ∀ (u : F) (v : F×Y), Q ![(u,0),v]=S ![(u,0),v])
    (τ : ℝ) (u : F×Y)
    (hu : ∀ v : F×Y, ((1-τ)•S+τ•Q) ![u,v]=0) : u=0 := by
  let P := (1-τ)•S+τ•Q
  have hP : ∀ v : F×Y, P ![u,v]=0 := hu
  have hz (i : I) : u.2 i=0 := by
    let x : F×Y := (X i,0)
    have hPx : P ![x,u]=u.2 i := by
      change (1-τ)*S ![(X i,0),u]+τ*Q ![(X i,0),u]=u.2 i
      rw [hSame,hHam]
      ring
    have h0 := nativePairContraction_swap P x u
    rw [nativePairContraction_eval,nativePairContraction_eval,hPx,hP x,neg_zero] at h0
    exact h0
  have hU : u=(u.1,0) := Prod.ext rfl (funext hz)
  apply hS
  intro v
  have hQ : Q ![u,v]=S ![u,v] := by rw [hU]; exact hSame u.1 v
  have hp := hP v
  change (1-τ)*S ![u,v]+τ*Q ![u,v]=0 at hp
  rw [hQ] at hp
  linarith

omit [Fintype I] in
/-- The mixed block indeed determines pairing with every normal
direction by the coordinate basis, interpreted with its actual
modeled scaling in the product. -/
theorem actual_vector_zero_mixed_pairing_expands [Fintype I] [DecidableEq I]
    (S : Alt2) (u v : F) (y : Y) :
    S ![(u,0),(v,y)]=S ![(u,0),(v,0)] +
      ∑ i, y i * S ![(u,0),(0,Pi.single i (1:ℝ))] := by
  let K := nativePairContraction S (u,0)
  have hsum : ∑ i, y i • Pi.single i (1:ℝ)=y := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hB : (v,y)=(v,0)+∑ i, y i • ((0:F),Pi.single i (1:ℝ)) := by
    let L : Y→L[ℝ](F×Y) := ContinuousLinearMap.inr ℝ F Y
    have h := congrArg L hsum
    rw [map_sum] at h
    simp only [map_smul] at h
    change (∑ i, y i • ((0:F),Pi.single i (1:ℝ)))=(0,y) at h
    rw [h]
    simp
  simp_rw [←nativePairContraction_eval]
  change K (v,y)=K (v,0)+∑ i, y i * K (0,Pi.single i (1:ℝ))
  rw [hB,map_add,map_sum]
  simp only [map_smul,smul_eq_mul]

#print axioms actual_vector_zero_mixed_pencil_left_nondegenerate
#print axioms actual_vector_zero_mixed_pairing_expands
end CannasHarness.Smooth.Ch30BookCircle
