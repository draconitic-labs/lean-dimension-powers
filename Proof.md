# Polynomial coordinates for a space and its square

Fix $n\ge 0$ and put $d=n+1$. We want a subset $K$ of $E=\mathbb R^d$ which meets every closed set of size at least the continuum, yet whose square has an embedding in which no point has $d$ rational coordinates. The first condition forces $\operatorname{ind}K\ge n$. The second gives $\operatorname{ind}(K\times K)\le n$. The diagonal embedding then gives both equalities.

## Why counting coordinates bounds dimension

Suppose a subspace of a finite real coordinate space has fewer than $k$ coordinates in a dense set $D$ at each point. We show that its small inductive dimension is less than $k$.

For $k=0$ the space must be empty. Otherwise take a basis of boxes with endpoints in $D$, restricted to the subspace. At a point of the relative frontier of a box, at least one coordinate equals one of its endpoints. Delete all endpoints of this particular box from $D$. The new set remains dense and each frontier point now has fewer than $k-1$ hits. Induction bounds the dimension of each frontier, as required by the definition of small inductive dimension.

[The Lean argument](Powers/Upper.lean) permits any open one-dimensional factors whose frontiers are finite subsets of $D$.

## Interpolation and selection

For $x\in E$ write $P_x(t)=\sum_{i=0}^{d-1}x_i t^i$. At the $2d$ distinct positive numbers $t=1,\ldots,2d$ take the coordinates

$$L_t(x,y)=P_x(t)+t^dP_y(t).$$

This is evaluation of the polynomial with concatenated coefficient vectors. Its Vandermonde matrix is invertible, so the coordinates induce the product topology. More importantly, **any $d$ of them determine $x$ when $y$ is fixed**. The same holds for $y$ when $x$ is fixed, since $t^d\ne0$. On the diagonal the factor is $1+t^d$, also nonzero.

Call a pair bad if at least $d$ of its coordinates are rational. For any specified $d$ locations and rational values there is at most one solution in each of the three situations above. This gives [countable sections and a countable bad diagonal](Powers/Coordinates.lean).

Second countability bounds the number of closed subsets of $E$ by the continuum $\mathfrak c$. Well-order the closed sets of size at least $\mathfrak c$ so each initial segment has size less than $\mathfrak c$. At each stage choose a point of the current set, avoiding the bad diagonal and bad pairs in either order with earlier choices. With $\kappa$ predecessors this rules out at most $\aleph_0+\kappa\aleph_0<\mathfrak c$ points, even if $\mathfrak c$ is singular.

The [set of choices](Powers/Selection.lean) is our $K$. Using $D=\mathbb Q$ and $k=d$ gives the bound on its square.

## Why the selected set has dimension at least n

Suppose instead that $\operatorname{ind}K<n$. We construct $n$ continuous real functions $H_i$ on $E$, one per coordinate $1\le i\le n$, satisfying

$$y_i\le0\ \Longrightarrow\ H_i(y)<0,\qquad
y_i\ge1\ \Longrightarrow\ H_i(y)>0.$$

We will arrange that no point of $K$ is a common zero.

### Removing one dimension at a time

Keep a countable family of relatively closed sets $A_m$ in $K$ covering all surviving points, each of dimension less than $r+1$. Initially we can just repeat $K$.

For each $A_m$ choose a countable basis with frontiers of dimension less than $r$. These frontiers, taken together, form the next countable family of closed subsets of $K$. Write $Z$ for the part of the old union outside the new union. Each $Z\cap A_m$ is closed in $Z$ and has a clopen basis since the corresponding frontiers have disappeared. This is the [dimension reduction](Powers/Layers.lean).

Two disjoint closed subsets of $Z$ can be separated by a clopen set. Here are the details of the [separation argument](Powers/Separate.lean).

1. In any second-countable space with a clopen basis, choose a countable clopen cover subordinate to the complements of the two closed sets. Subtract earlier members from each member. The resulting pieces remain clopen and are disjoint, so assigning each piece to an allowed side gives a clopen split.
2. Start with the two closed sets in $Z$. At step $m$ use the preceding split on $Z\cap A_m$ to enlarge the two sets by complementary pieces of that closed subspace. They remain closed and disjoint in $Z$. By normality thicken them to disjoint closed neighborhoods. The unions of the interiors on the two sides are disjoint, open and cover $Z$.

Apply this to $Z\cap\{y_i\le 1/3\}$ and $Z\cap\{y_i\ge 2/3\}$. Adjoin the ambient half-spaces $y_i\le 0$ and $y_i\ge 1$ to their respective parts, obtaining $L$ and $R$. Neither set meets the closure of the other. For points of $Z$ this uses the clopen split and for the half-spaces it follows from the gaps at the ends. Thus

$$H_i(y)=\operatorname{dist}(y,L)-\operatorname{dist}(y,R)$$

has the desired signs and never vanishes on $Z$. Every surviving point now belongs to the new family. After [iterating this construction](Powers/Cuts.lean) $n$ times, the last family consists of sets of dimension less than zero, all empty.

### The common zeros cannot miss K

Fix any $y_0=t\in\mathbb R$. Map the unit $n$-cube into itself by subtracting $H_i(t,x)$ from $x_i$ and clipping the result to $[0,1]$ in each coordinate. At a fixed point, a negative $H_i$ would strictly increase the coordinate unless $x_i=1$, where its sign must be positive. A positive $H_i$ is impossible for the analogous reason at zero.

The [cubical fixed-point theorem](https://github.com/harfe/fixed-point-theorems-lean4/blob/93a3eed3364281a9dbf9652bb52356a8db65057c/FixedPointTheorems/apply_cubical_sperner.lean#L235) therefore supplies a simultaneous zero on [each slice](Powers/Main.lean#L22). The common zero set is closed and projects onto all of $\mathbb R$, so its size is at least $\mathfrak c$. It must meet $K$, the required contradiction.
