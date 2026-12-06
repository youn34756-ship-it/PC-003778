# Sharp uniform locality for annihilators of even-occupation Dicke states

Jing-Hong Han — College of Science, China Agricultural University

Physics Commons PC-3778, restricted formal target: `evenOccupation_uniformLocalRightFactors`.

**Status:** the registered even-occupation annihilator theorem has passed Lean 4.35.0 and the official-style `lake comparator` in [GitHub Actions run 28](https://github.com/youn34756-ship-it/PC-003778/actions/runs/47655894081), at [verified commit 2f1e0546](https://github.com/youn34756-ship-it/PC-003778/commit/2f1e0546bd33f43978ac77bf5f04a847aa706c6d). The sharpness proof is analytical; the registered machine-checked statement is the existence theorem. This establishes the even-occupation annihilator subproblem, not the arbitrary-selection or energy-assignment problem. Independent Physics Commons review has not yet occurred.

## Theorem

Let d ≥ 2, r ≥ 1, N ≥ r. Fix a label b in the local basis. Let H be a sum of cyclic length-r operators embedded by tensoring with identities on the complement. Suppose H annihilates every unnormalized Dicke vector D_m with m_b even. Then the right-projector decomposition in the official statement holds with R = 2r (even without Hermiticity). If N > 2r, it already holds with R = r. The uniform bound 2r is sharp even for Hermitian H.

## 1. Local support

For a proper block B of size s < N, every occupation ν on B can be completed to an allowed occupation m: fill the N−s outside sites with a label other than b if ν_b is even, or with exactly one b and otherwise that other label if ν_b is odd. Thus the joint local reduced support projector S_B is the full symmetric projector P_B (entries 1/M_B(ν) between words of equal occupation ν, zero otherwise). At s = N the projector instead includes precisely the selected occupations, since coordinatewise domination between two occupations of size N implies equality.

## 2. Parity rigidity when N > 2r

For a word u let n(u) be its occupation. Write H = Σ_j embed(h_j). For δ ∈ Z^d with Σ_a δ_a = 0, define

    f_{j,δ}(w) = Σ_{v : n(v) = n(w)+δ} (h_j)_{w,v},
    F_δ(u) = Σ_j f_{j,δ}(u|B_j).

Here occupation equalities with δ are in Z^d. By expanding the embedded matrix and fixing the outside word, (H D_m)_u = F_{m−n(u)}(u). If n(u)+δ is not nonnegative then F_δ(u)=0 too: a nonzero summand would provide a global input word of that occupation. Consequently F_δ(u)=0 whenever n(u)_b+δ_b is even.

Fix an arbitrary word u. In each coordinate choose two distinct labels b and c_i ≠ b, with u_i among them. On this binary cube each summand depends on at most r coordinates. The parity sign χ(x)=(-1)^{n(x)_b} obeys F_δ = −(-1)^{δ_b} χ F_δ. Multiplication by χ interchanges Walsh characters indexed by a subset and its complement. The Fourier support of F_δ has degrees at most r, whereas χ F_δ has degrees at least N−r. For N>2r these are disjoint, proving F_δ=0 on the cube and hence at u.

An alternative avoiding Fourier theory: expand Σ_x χ(x)|F_δ(x)|² into pairs of summands. For each pair their supports have union of size ≤ 2r, so flipping one outside coordinate changes χ and leaves the pair product unchanged. Its signed sum vanishes. On the only parity where F_δ might be nonzero, χ is constant, hence the sum of nonnegative squared moduli is zero. This also proves F_δ=0.

Since u and δ were arbitrary, H annihilates all Dicke vectors.

## 3. Range-preserving decomposition for annihilators of the full symmetric family

We prove a stronger finite-set statement, valid for any collection of local supports B_j, not necessarily intervals. It applies whenever all F_δ=0.

Fix δ with Σ δ_a=0 and choose a reference label c=c(δ) with δ_c≥0. For A⊆B_j define the anchored Möbius component

    g_{j,A,δ}(w_A) = Σ_{T⊆A} (−1)^{|A|−|T|} f_{j,δ}(w_T c_{B_j\T}).

The notation means the word agreeing with w_A on T and equal to c elsewhere in B_j. Inclusion-exclusion gives f_{j,δ}(w)=Σ_{A⊆B_j} g_{j,A,δ}(w|A). Each g vanishes if any of its A coordinates is c.

Crucially, g_{j,A,δ}(w_A)=0 if n(w_A)+δ is not a nonnegative occupation. If it has a negative component a, then a≠c because δ_c≥0. At every T⊆A, the number of a's in the reference-filled word is at most n(w_A)_a, so every f term in this component vanishes. The total of n(w_A)+δ is |A|.

Define an A-supported matrix L_{j,A,δ} by

    L(w,v) = g_{j,A,δ}(w)/M_A(n(w)+δ) if n(v)=n(w)+δ,
             0 otherwise,

where M_A(q) counts words of occupation q. In the first case M_A(q)>0 (it includes v); for any valid q of total |A|, at least one such word exists. Its δ row sum is exactly g, including the invalid-occupation case, and every other shift row sum is zero.

Global cancellation: apply the anchored Möbius component on the full site set to F_δ=0. For any fixed A the components of the summands with A not contained in their supports vanish, since toggling an unused coordinate pairs opposite signs. The remaining components agree with g_{j,A,δ}. Hence

    Σ_{j:A⊆B_j} g_{j,A,δ}=0.

The lift g↦L is linear and depends only on A and δ, not j, so Σ_{j:A⊆B_j} L_{j,A,δ}=0. Embed these lifts into the original local blocks. Define

    k_j = h_j − Σ_δ Σ_{A⊆B_j} embed_A^{B_j}(L_{j,A,δ}).

The sum over δ can be restricted to the finite set of integer shifts in [−r,r]^d with zero total. All corrections cancel globally by the preceding identity, and consistency of nested embeddings. For a fixed δ, embedding an A-matrix into B_j preserves its occupation-shift row sum, since outside A the input is forced equal to the output. Thus the δ row sum of k_j is f_{j,δ}−Σ_A g_{j,A,δ}=0. All other shifts vanish automatically. Therefore k_j D_ν=0 for each local occupation ν, so k_j P_{B_j}=0. We have

    H = Σ_j embed_{B_j}(k_j)
      = Σ_j embed_{B_j}(k_j(1−P_{B_j})).

## 4. Uniform bound

Take R=2r. For N>2r the preceding decomposition has range r and P_{B_j}=S_{B_j}. Enlarge each length-r block to the length-2r block at the same start. Its symmetric space lies inside Sym^r(C^d) tensor the remaining sites (each global symmetric vector is invariant under permutations of its first r sites). Thus the enlarged k_j also annihilates the length-2r symmetric projector and can multiply its complement on the right. For N≤2r the required block has size N. At start zero its embedding is the identity on matrices. Since H annihilates all selected D_m, it annihilates their span projector S, and H=H(1−S). Set the factor at zero to H and all others to zero. This proves the precise official theorem.

## 5. Sharpness

For N=2r, split the chain into disjoint consecutive blocks A,B of size r. Let Q_A and Q_B be diagonal sign operators (-1)^{n(u|A)_b} and (-1)^{n(u|B)_b}, respectively. H=Q_A−Q_B is Hermitian and range r. On even occupations the signs agree, so H D_m=0. On the Dicke vector with one b and all other labels a fixed non-b label, the signs differ on every basis word, so H D_m≠0.

Any decomposition with R<2r would use only proper blocks; their S_B are full local symmetric projectors. Every global Dicke vector lies in the local symmetric support on every such block. Thus every proposed summand would annihilate the one-b Dicke vector, contradiction. Hence R≥2r and the optimal uniform bound is 2r.

## Source

Keita Omiya, *Any local Hamiltonian with ferromagnetic quantum many-body scars has a generalized Shiraishi–Mori form*, arXiv:2601.11806, Sections 7–8, https://arxiv.org/abs/2601.11806. Official PC-3778 package and statement: https://openrsi.foundation/openrsi-physics/#commons/p/PC-3778.

Novelty beyond the official even-occupation target remains subject to literature and independent review.
