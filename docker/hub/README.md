# Docker Hub descriptions

The short description and overview of each Docker Hub repository Botge publishes:
[`mrewy/botge`](https://hub.docker.com/r/mrewy/botge),
[`mrewy/botge-quantum`](https://hub.docker.com/r/mrewy/botge-quantum),
[`mrewy/botge-chemistry`](https://hub.docker.com/r/mrewy/botge-chemistry),
[`mrewy/botge-analysis`](https://hub.docker.com/r/mrewy/botge-analysis),
[`mrewy/botge-robotics`](https://hub.docker.com/r/mrewy/botge-robotics), and
[`mrewy/botge-orbital`](https://hub.docker.com/r/mrewy/botge-orbital).

Each folder is named after its repository and holds two files:

- `description.txt`: the short description, one line of at most 100 characters.
- `overview.md`: the repository overview shown on Docker Hub. Link with absolute URLs, because
  Docker Hub can't resolve paths in this repository.

The `dockerhub-description.yml` workflow checks both files on pull requests and pushes them to
Docker Hub when they change on `main`. Edit them here rather than on Docker Hub, or the next sync
overwrites the change.
