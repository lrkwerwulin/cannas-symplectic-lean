import CannasHarness.Chapter09NativeNormalFiber
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalBundleMaps
open Ch09NativeNormalFiber
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def toCotangent (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (n : OrthogonalNormalBundle S g) : CotangentBundle F N :=
  ⟨n.1.1,normalCotangent S g w hLag n.1.1 ⟨(show E from n.1.2.snd),n.2.2⟩⟩

def ofCotangent (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (z : CotangentBundle F N) : OrthogonalNormalBundle S g :=
  orthogonalNormalPoint z.proj ((normalCotangent S g w hLag z.proj).symm z.snd)

theorem of_toCotangent (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (n : OrthogonalNormalBundle S g) :
    ofCotangent S g w hLag (toCotangent S g w hLag n)=n := by
  rcases n with ⟨⟨q,⟨p,v⟩⟩,hbase,hv⟩
  change p=S.inclusion q at hbase
  subst p
  change orthogonalNormalPoint q
    ((normalCotangent S g w hLag q).symm ((normalCotangent S g w hLag q) ⟨v,hv⟩))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem to_ofCotangent (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (z : CotangentBundle F N) :
    toCotangent S g w hLag (ofCotangent S g w hLag z)=z := by
  rcases z with ⟨q,ξ⟩
  change (⟨q,(normalCotangent S g w hLag q) ((normalCotangent S g w hLag q).symm ξ)⟩ :
    CotangentBundle F N)=⟨q,ξ⟩
  rw [LinearEquiv.apply_symm_apply]

/-- Set-theoretic total-bundle equivalence with its literal linear
fiber maps. Topology/smoothness is proved by later native chart assembly. -/
def totalEquiv (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) :
    OrthogonalNormalBundle S g ≃ CotangentBundle F N where
  toFun := toCotangent S g w hLag
  invFun := ofCotangent S g w hLag
  left_inv := of_toCotangent S g w hLag
  right_inv := to_ofCotangent S g w hLag

theorem toCotangent_point (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (q : N) (v : orthogonalNormalFiber S g q) :
    toCotangent S g w hLag (orthogonalNormalPoint q v)=⟨q,normalCotangent S g w hLag q v⟩ := rfl

theorem toCotangent_pair (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (n : OrthogonalNormalBundle S g) (u : F) :
    (toCotangent S g w hLag n).snd u=
      Form.eval₂ w.form (S.inclusion n.1.1) (show E from n.1.2.snd)
        (mfderiv IF IE S.inclusion n.1.1 u) :=
  normalCotangent_apply S g w hLag n.1.1 ⟨(show E from n.1.2.snd),n.2.2⟩ u

theorem ofCotangent_pair (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (z : CotangentBundle F N) (u : F) :
    Form.eval₂ w.form (S.inclusion z.proj) (show E from (ofCotangent S g w hLag z).1.2.snd)
      (mfderiv IF IE S.inclusion z.proj u)=z.snd u :=
  normalCotangent_inverse_pairing S g w hLag z.proj z.snd u

def ambientLift (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (z : CotangentBundle F N) : N × TangentBundle IE M :=
  (ofCotangent S g w hLag z).1

#print axioms of_toCotangent
#print axioms to_ofCotangent
#print axioms toCotangent_pair
#print axioms ofCotangent_pair
end CannasHarness.Smooth.Ch09NormalBundleMaps
